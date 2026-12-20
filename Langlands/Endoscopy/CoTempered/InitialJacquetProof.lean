import Langlands.Endoscopy.CoTempered.InitialJacquet
import Langlands.Endoscopy.CoTempered.InitialSign
import Langlands.Representation.Classification.BernsteinOrderZeroPositivity
import Langlands.Representation.Exponents.WeylBranchMultiplicityExtraction
import Langlands.Representation.Filtration.LengthTwoMatching

/-! # Vanishing of positive derivatives from almost supercuspidality -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

universe u g r w v a t

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (Y : F.TopologicalData)
    {G : Type g} [Group G] [TopologicalSpace G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

open Aubert.General

/-- Positive composition multiplicity of the external tensor gives an
irreducible quotient of a subrepresentation of the normalized Jacquet module. -/
theorem ClassicalLevi.occurs_of_multiplicity [NonarchimedeanGroup G]
    {E : Type u} [Field E] [TopologicalSpace E] {P : Subgroup G} (L : ClassicalLevi E P)
    (π : SmoothRep.{0,g,r} ℂ G) (ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear L.k E))
    (τ : SmoothRep.{0,g,r} ℂ L.H) {n : ℕ} (hn : 0 < n)
    (hm : let J := (normalizedJacquetFunctor L.U L.M L.closed L.decomp.levi_le_normalizer).obj π
          let V := (Representation.tprod (ρ.representation.comp (MonoidHom.fst _ L.H))
            (τ.representation.comp (MonoidHom.snd (GeneralLinear L.k E) _))).comp L.equiv.toMonoidHom
          HasJordanHolderMultiplicity J.obj (Rep.of V) n) :
    L.Occurs π ρ τ := by
  dsimp only at hm
  refine ⟨?_, WeylBranchPieces.isSubquotient_of_positive_multiplicity hm hn⟩
  obtain ⟨l, s, hs, rfl⟩ := hm
  obtain ⟨⟨i, ⟨e⟩⟩⟩ := (Nat.card_pos_iff.mp hn).1
  exact LengthTwo.isIrreducible_of_equiv e (hs i)

/-- Check the first derivative occurrence condition directly from a finite
sum of actual Jordan–Hölder multiplicities, allowing repeated residual labels. -/
theorem JacquetTwistOccurs.of_derivative_sum [NonarchimedeanGroup G]
    (C : letI := Y.topology; ClassicalParabolics F.Carrier G)
    (π : SmoothRep.{0,g,r} ℂ G) (m : ℕ) (s : ℝ)
    (P : Subgroup G) (h : letI := Y.topology; Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P)
    (hm : letI := Y.topology; (C.levi P h).k = m) {U : Type a} (z : U →₀ ℕ) :
    letI := Y.topology
    let L := C.levi P h
    ∀ (ρ : GeneralLinear.SupercuspidalRep.{u,r} (F := F.Carrier) (n := L.k)),
      IsUnitarizable ρ.obj.representation →
      ∀ {I : Type t} (b : Finset I) (j : I → U) (τ : I → SmoothRep.{0,g,r} ℂ L.H)
        (n : I → ℕ), z = ∑ i ∈ b, Finsupp.single (j i) (n i) →
        (∀ i ∈ b,
          let J := (normalizedJacquetFunctor L.U L.M L.closed L.decomp.levi_le_normalizer).obj π
          let W := (Y.segmentFactor ρ.obj s).representation
          let V := (Representation.tprod (W.comp (MonoidHom.fst _ L.H))
            ((τ i).representation.comp (MonoidHom.snd (GeneralLinear L.k F.Carrier) _))).comp
              L.equiv.toMonoidHom
          HasJordanHolderMultiplicity J.obj (Rep.of V) (n i)) →
        z ≠ 0 → JacquetTwistOccurs Y C π m s := by
  let := Y.topology
  intro L ρ hu I b j τ n hz hn hne
  have hp : ∃ i ∈ b, 0 < n i := by
    by_contra! h0
    apply hne
    rw [hz]
    exact Finset.sum_eq_zero fun i hi => by simp [Nat.eq_zero_of_le_zero (h0 i hi)]
  obtain ⟨i, hi, hpos⟩ := hp
  exact ⟨P, h, hm, ρ, τ i, hu, L.occurs_of_multiplicity π _ _ hpos (hn i hi)⟩

variable [IsTopologicalGroup G]

/-- A real determinant twist between two unitarizable models has exponent zero. -/
theorem unitary_segmentFactor_exponent {m : ℕ} (hm : 0 < m) (s : ℝ)
    (ρ : letI := Y.topology; SmoothRep.{0,u,r} ℂ (GeneralLinear m F.Carrier))
    (hi : letI := Y.topology; ρ.IsIrreducible)
    (hu : letI := Y.topology; IsUnitarizable ρ.representation)
    (ht : letI := Y.topology; IsUnitarizable (Y.segmentFactor ρ s).representation) :
    s = 0 := by
  let := Y.topology
  obtain ⟨ω, hω, hnorm⟩ :=
    _root_.Langlands.Classification.exists_hasScalarCharacter_norm_one_of_isUnitarizable
      F Y ρ hi hu
  have hχ := Y.hasScalarCharacter_segmentFactor ρ s hω
  have : Representation.IsIrreducible ρ.representation := hi
  have : Nontrivial ρ := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (GeneralLinear m F.Carrier)) ρ.representation.asModule
  obtain ⟨x, hx⟩ := exists_ne (0 : ρ)
  let z := Units.mk0 Y.uniformizer (UnitaryWeylRigidity.uniformizer_ne_zero Y)
  have h := UnitaryWeylRigidity.norm_eq_one_of_isUnitarizable ht (hχ z) hx
  rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, hnorm, one_mul,
    MonoidHom.comp_apply, Y.norm_determinantPowerCharacter_scalar] at h
  have he : (m : ℝ) * s = 0 := by
    apply _root_.Langlands.Classification.eq_of_normalizedAbs_uniformizer_rpow_eq Y
    rw [Real.rpow_zero]
    exact h
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

/-- Exclude every nontrivial real twist in a maximal Jacquet module. -/
theorem JacquetTwistOccurs.exponent_zero
    {C : letI := Y.topology; ClassicalParabolics F.Carrier G}
    {π : SmoothRep.{0,g,r} ℂ G} {m : ℕ} {s : ℝ}
    (h : JacquetTwistOccurs Y C π m s)
    (hπ : letI := Y.topology; IsAlmostSupercuspidal C π) : s = 0 := by
  let := Y.topology
  obtain ⟨P, hP, _, ρ, τ, hu, hocc⟩ := h
  let L := C.levi P hP
  let ρ' := GeneralLinear.SupercuspidalRep.twist (Y.determinantPowerCharacter L.k s)
    (Y.isOpen_ker_determinantPowerCharacter L.k s)
    (Y.ker_determinant_le_ker_determinantPowerCharacter L.k s) ρ
  have ht := hπ.2 P hP ρ'.obj τ ρ'.property.1 ρ'.property.2 hocc
  exact unitary_segmentFactor_exponent Y L.pos s ρ.obj ρ.property.1 hu ht

private theorem pow_apply_zero {U : Type a} {D : Module.End ℕ (U →₀ ℕ)}
    {z : U →₀ ℕ} (h : D z = 0) {k : ℕ} (hk : 0 < k) : (D ^ k) z = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ, Module.End.mul_apply, h, map_zero]

/-- The positive derivative vanishes and every block of length at least two is simple. -/
theorem initialJacquet : InitialJacquetStatement.{u,g,r,w,v,a} := by
  intro p hp F Y G hG tG gG t₂ lc td
  let := Y.topology
  intro C π₀ hπ W iW dim S σ U q₀ p₀ A D D' hJ c d hd hm
  obtain ⟨hi, ha, hall⟩ := hJ
  obtain ⟨hcomm, hfull, hprev, hmatch⟩ := hall c d hd hm
  have hD' : D' c d (Finsupp.single p₀ 1) = 0 := by
    by_contra h
    have he := (hmatch h).exponent_zero Y hπ
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hD : D c d (Finsupp.single q₀ 1) = 0 := by
    apply hi
    rw [hcomm, ha, hD', map_zero]
  have hk := Multiset.count_pos.mpr hm
  have hz := pow_apply_zero hD hk
  refine ⟨?_, hfull.mpr hz⟩
  by_contra! h
  exact hprev h hz (pow_apply_zero hD (by omega))

/-- Apply the deduction directly to the smaller parameter in the sign calculation. -/
theorem Setting.initialBlocks_of_almost {W : Type w} [DecidableEq W]
    {S : DerivativeSystem.{w,v} W} (T : Setting.{w,v,t} S)
    (C : letI := Y.topology; ClassicalParabolics F.Carrier G)
    (π₀ : SmoothRep.{0,g,r} ℂ G)
    (hπ : letI := Y.topology; IsAlmostSupercuspidal C π₀)
    {dim : W → ℕ} {U : Type a} {q₀ p₀ : U} {A : Module.End ℕ (U →₀ ℕ)}
    {D D' : W → ℕ → Module.End ℕ (U →₀ ℕ)}
    (hJ : InitialJacquetInputs Y C π₀ dim S T.σ₀ q₀ p₀ A D D') : T.initialBlocks := by
  have h := initialJacquet Y C π₀ hπ dim S T.σ₀ q₀ p₀ A D D' hJ
  rw [T.param₀] at h
  exact h

end Langlands.Endoscopy.CoTempered

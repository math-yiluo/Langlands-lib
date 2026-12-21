import Langlands.Endoscopy.TransferFactor.MaximalTorus
import Langlands.Endoscopy.SimultaneousTransfer.Bifactor
import Langlands.Endoscopy.Weighted.RootFactor
import Mathlib.FieldTheory.Galois.Infinite

/-! # Root fields and the ordinary specialization of the MW root product

For the identity twist, form the root data of Mœglin–Waldspurger I.2.2 from
Langlands–Shelstad §§2.5 and 3.3, including the orbits contributing one.
-/

noncomputable section
namespace Langlands.Endoscopy.TransferFactor
open SimultaneousTransfer
universe u
variable {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]

/-- A character of the units extended by zero. -/
def extendRootCharacter {E : Type u} [Field E] (f : Eˣ →* ℂˣ) : E →*₀ ℂ where
  toFun := chiValue f
  map_zero' := by simp [chiValue]
  map_one' := by simp [chiValue]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [chiValue, hx]
    by_cases hy : y = 0
    · simp [chiValue, hy]
    simp [chiValue, hx, hy, mul_ne_zero hx hy, Units.mk0_mul]

/-- Read a simultaneous-transfer term in the weighted root-factor convention. -/
def weightedTerm (r : RootTerm F) : Weighted.RootFactor r.K where
  kind := Weighted.restrictedRootCase r.typeTwo r.dualNorm
  a := r.a
  χ := extendRootCharacter r.χ

variable (ρ : Representation ℤ (K ≃ₐ[F] K) X)

/-- The action used to take the stabilizer of a root. -/
abbrev rootAction : MulAction (K ≃ₐ[F] K) X where
  smul σ x := ρ σ x
  one_smul x := by change ρ 1 x = x; simp
  mul_smul σ τ x := by change ρ (σ * τ) x = ρ σ (ρ τ x); simp

/-- The root field `F_{+α}` in Langlands–Shelstad §2.5. -/
def rootField (α : X) : IntermediateField F K :=
  let _ := rootAction ρ
  IntermediateField.fixedField (MulAction.stabilizer (K ≃ₐ[F] K) α)

lemma mem_rootField_iff (α : X) (x : K) :
    x ∈ rootField ρ α ↔ ∀ σ : K ≃ₐ[F] K, ρ σ α = α → σ x = x := by
  let _ := rootAction ρ
  exact IntermediateField.mem_fixedField_iff (MulAction.stabilizer (K ≃ₐ[F] K) α) x

variable {ρ} {R : Finset X} {a : X → Kˣ} {χ : X → Kˣ → ℂˣ}
  {γ : Multiplicative X →* Kˣ} {α : X}

/-- Finite root orbits suffice even for an infinite Galois splitting field. -/
lemma rootField_finite [IsGalois F K] (hR : IsGaloisRootSet ρ R) (hα : α ∈ R) :
    FiniteDimensional F (rootField ρ α) := by
  let _ := rootAction ρ
  let H := MulAction.stabilizer (K ≃ₐ[F] K) α
  have hfin : (MulAction.orbit (K ≃ₐ[F] K) α).Finite := by
    refine R.finite_toSet.subset ?_
    rintro _ ⟨σ, rfl⟩
    exact hR.galois_mem σ α hα
  have : Finite (MulAction.orbit (K ≃ₐ[F] K) α) := hfin
  have : H.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr
    (Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer (K ≃ₐ[F] K) α))
  have hle : H ≤ (rootField ρ α).fixingSubgroup :=
    (IntermediateField.le_iff_le _ _).mp le_rfl
  have : (rootField ρ α).fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_le hle
  exact (InfiniteGalois.isOpen_iff_finite _).mp
    (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (InfiniteGalois.fixingSubgroup_isClosed _))

/-- Restrict `χ_α` to the units of its root field. -/
def rootCharacter (hχ : IsChiDatum ρ R χ) (hα : α ∈ R) : (rootField ρ α)ˣ →* ℂˣ := by
  let ι := Units.map ((rootField ρ α).val : rootField ρ α →* K)
  have hι : ∀ x, ι x ∈ rootFieldUnits ρ α := fun x =>
    (mem_rootField_iff ρ α _).mp x.val.property
  refine { toFun := fun x => χ α (ι x), map_one' := ?_, map_mul' := ?_ }
  · have h := hχ.map_mul α hα (ι 1) (hι _) (ι 1) (hι _)
    rw [← map_mul, one_mul] at h
    exact mul_left_cancel (show χ α (ι 1) * χ α (ι 1) = χ α (ι 1) * 1 by rw [mul_one, ← h])
  · intro x y
    rw [map_mul, hχ.map_mul α hα _ (hι x) _ (hι y)]

/-- View a nonzero element fixed by the root stabilizer in the root field. -/
def rootUnit (x : Kˣ) (hx : x ∈ rootFieldUnits ρ α) : (rootField ρ α)ˣ :=
  Units.mk0 ⟨x, (mem_rootField_iff ρ α _).mpr hx⟩ (fun h => x.ne_zero (congrArg Subtype.val h))

lemma rootValue_mem (hγ : IsRationalPoint ρ γ) (α : X) :
    γ (Multiplicative.ofAdd α) ∈ rootFieldUnits ρ α := by
  intro σ hσ
  exact (hγ σ α).symm.trans (by rw [hσ])

lemma rootDatum_mem (ha : IsADatum ρ R a) (hα : α ∈ R) : a α ∈ rootFieldUnits ρ α := by
  intro σ hσ
  exact (ha.galois σ α hα).symm.trans (by rw [hσ])

/-- One term for the ordinary case, where there are no multipliable restricted roots. -/
def ordinaryTerm [IsGalois F K] (hR : IsGaloisRootSet ρ R) (ha : IsADatum ρ R a)
    (hχ : IsChiDatum ρ R χ) (hγ : IsRationalPoint ρ γ) (s : X → ℂˣ)
    (hreg : ∀ β ∈ R, rootValue γ β ≠ 1) (hα : α ∈ R) : RootTerm F where
  K := rootField ρ α
  finite := rootField_finite hR hα
  typeTwo := false
  dualNorm := s α
  norm := rootUnit _ (rootValue_mem hγ α)
  a := rootUnit _ (rootDatum_mem ha hα)
  χ := rootCharacter hχ hα
  nonzero := by
    have hn : ((rootUnit _ (rootValue_mem hγ α)).val : rootField ρ α) ≠ 1 :=
      fun h => hreg α hα (congrArg Subtype.val h)
    by_cases hs : s α = 1
    · simp [SimultaneousTransfer.rootArgument, hs]
    · simp only [SimultaneousTransfer.rootArgument, ite_eq_right hs, Bool.false_eq_true, ↓reduceIte]
      exact div_ne_zero (sub_ne_zero.mpr hn) (Units.ne_zero _)

lemma out_mem_of_mem_orbits (hR : IsGaloisRootSet ρ R) {O : Quotient (orbitSetoid ρ)}
    (hO : O ∈ orbits ρ R) : O.out ∈ R := by
  classical
  obtain ⟨β, hβ, h⟩ := Finset.mem_image.mp hO
  obtain ⟨σ, hσ⟩ : ∃ σ, ρ σ β = O.out := Quotient.exact (O.out_eq.trans h.symm)
  exact hσ ▸ hR.galois_mem σ β hβ

/-- All Galois orbits of roots, including those from the endoscopic group. -/
def ordinaryProduct [IsGalois F K] (hR : IsGaloisRootSet ρ R) (ha : IsADatum ρ R a)
    (hχ : IsChiDatum ρ R χ) (hγ : IsRationalPoint ρ γ) (s : X → ℂˣ)
    (hreg : ∀ β ∈ R, rootValue γ β ≠ 1) : RootProduct F where
  Orbit := ↥(orbits ρ R)
  term O := ordinaryTerm hR ha hχ hγ s hreg (out_mem_of_mem_orbits hR O.property)

open Classical in
/-- The dual norm in the untwisted setting is the value of the coroot at `s_T`.
The value off the root set is immaterial. -/
def dualRootValue {J : Type*} {Y : Type*} [AddCommGroup Y] (P : RootDatum J X Y)
    (sT : Multiplicative Y →* ℂˣ) (β : X) : ℂˣ :=
  if h : ∃ j, P.root j = β then sT (Multiplicative.ofAdd (P.coroot h.choose)) else 1

lemma dualRootValue_root {J : Type*} {Y : Type*} [AddCommGroup Y] (P : RootDatum J X Y)
    (sT : Multiplicative Y →* ℂˣ) (j : J) :
    dualRootValue P sT (P.root j) = sT (Multiplicative.ofAdd (P.coroot j)) := by
  have h : ∃ k, P.root k = P.root j := ⟨j, rfl⟩
  rw [dualRootValue, dite_eq_left h, P.root.injective h.choose_spec]

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme

/-- Ordinary specialization of the MW explicit root product on actual tori.
The hypothesis on `s` is the identification of endoscopic roots with the roots
whose dual norm is one (MW I.2.2, cases (a) and (d)). -/
def MWRootComparisonStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
    {T TH : CommGroupScheme (Spec (CommRingCat.of F))}
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (i : T.toGrp ⟶ G) (j : TH.toGrp ⟶ H) (f : TH ⟶ T)
    (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (γH : Lie.AffinePoints TH.toGrp F) (a : splitCharacters F K T → Kˣ)
    (χ : splitCharacters F K T → Kˣ → ℂˣ) (s : splitCharacters F K T → ℂˣ)
    (ha : IsADatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) a)
    (hχ : IsChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ)
    (_hs : ∀ α ∈ rootFinset K i, s α = 1 ↔ α ∈ rootFinsetFrom K i j f)
    (hreg : ∀ α ∈ rootFinset K i, rootValue (pointValues F K T (pointImage f γH)) α ≠ 1),
    let r := ordinaryProduct (rootFinset_isGaloisRootSet hG hi hT) ha hχ
      (isRationalPoint_pointValues F K T (pointImage f γH)) s hreg
    let w := fun o => weightedTerm (r.term o)
    let ν := fun o => (r.term o).norm.val
    let d := deltaIIOf K i j f a χ γH
    (r.deltaII : ℂ) = d ∧ Weighted.mwDeltaII w ν = d ∧
      Weighted.typeThreeCorrection w = 1 ∧ Weighted.correctedDeltaII w ν = d ∧ d ≠ 0

end Langlands.Endoscopy.TransferFactor

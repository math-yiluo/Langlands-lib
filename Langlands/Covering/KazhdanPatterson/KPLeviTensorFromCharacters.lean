import Langlands.Covering.KazhdanPatterson.KPEllipticRootTraceSeparation
import Langlands.Covering.KazhdanPatterson.KPTensorStarTraceStatement

/-! # Transfer of linear tensor factors from character identities -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open JacquetLanglands (IsRegularSemisimple HasCharacterValue)

attribute [local instance] trivialCoefficientAction

/-- Fixing all other coordinates in a proportionality of products. -/
private theorem proportional_factor {ι : Type} [Fintype ι] {X : ι → Type}
    (P : ∀ i, X i → Prop) (f g : ∀ i, X i → ℂ) (a b : ℂ) (ha : a ≠ 0)
    (hf : ∀ i, ∃ t, P i t ∧ f i t ≠ 0)
    (h : ∀ x : ∀ i, X i, (∀ i, P i (x i)) →
      a * ∏ i, f i (x i) = b * ∏ i, g i (x i)) (i : ι) :
    ∃ d : ℂ, ∀ t, P i t → f i t = d * g i t := by
  classical
  choose x hx hn using hf
  let rest (k : ∀ j, X j → ℂ) := ∏ j ∈ Finset.univ.erase i, k j (x j)
  have split (k : ∀ j, X j → ℂ) (t : X i) :
      ∏ j, k j (Function.update x i t j) = rest k * k i t := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  refine ⟨(a * rest f)⁻¹ * (b * rest g), fun t ht => ?_⟩
  have h' := h (Function.update x i t) (fun j => by
    by_cases hj : j = i
    · subst j; simpa using ht
    · rw [Function.update_of_ne hj]; exact hx j)
  rw [split, split, ← mul_assoc, ← mul_assoc] at h'
  rw [mul_assoc, ← h', inv_mul_cancel_left₀ (mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun j _ => hn j))]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n r : ℕ} {hn : (n : F) ≠ 0}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

section Levi

variable {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {B : BlockShape r}
  {V : KPGenuineLeviSmoothRep.{0, 0} ((K r).pointwiseMul (determinantTwist H c)) D.topology ε B}
  {x : B.Levi F} {a b : ℂ}

theorem HasKPLeviStarValue.unique (h : HasKPLeviStarValue hn K H c D ε B V x a)
    (h' : HasKPLeviStarValue hn K H c D ε B V x b) : a = b := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have : LocallyCompactSpace (leviPreimage B ((K r).pointwiseMul (determinantTwist H c))) :=
    ((B.isClosed_leviSubgroup F).preimage D.continuous_projection).locallyCompactSpace
  obtain ⟨_, ha⟩ := h
  obtain ⟨_, hb⟩ := h'
  exact ha.unique hb

private theorem character_zero_of_subsingleton {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {W : Type} [AddCommGroup W] [Module ℂ W] [Subsingleton W]
    {π : Representation ℂ G W} (hπ : IsAdmissible π) (g : G) : HasCharacterValue π hπ g 0 := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  intro μ _
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun f _ => ?_⟩
  rw [Character.distribution_apply, show Character.finiteRankIntegratedAction μ π hπ f = 0 from
    Subsingleton.elim _ _, map_zero, zero_mul]

theorem HasKPLeviStarValue.nontrivial (h : HasKPLeviStarValue hn K H c D ε B V x a)
    (ha : a ≠ 0) : letI := D.topology; Nontrivial V.obj := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have : LocallyCompactSpace (leviPreimage B ((K r).pointwiseMul (determinantTwist H c))) :=
    ((B.isClosed_leviSubgroup F).preimage D.continuous_projection).locallyCompactSpace
  apply not_subsingleton_iff_nontrivial.mp
  intro hV
  obtain ⟨had, hv⟩ := h
  exact ha (hv.unique (character_zero_of_subsingleton had _))

end Levi

section Block

variable {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
  {V : KPGenuineSmoothRep.{0, 0} (K.pointwiseMul (determinantTwist H c)) D.topology ε}
  {ρ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear r F)}

/-- Evaluate a supplied block lift using the total linear character function. -/
theorem IsKPCharacterLift.blockStarValue
    (h : IsKPCharacterLift hn K H c D ε (letI := D.topology; V.obj.representation) ρ.representation)
    (x : GeneralLinear r F) (hx : IsRegularSemisimple (x ^ n)) :
    HasKPBlockStarValue hn K H c D ε V x
      ((kpCharacterLiftConstant F r n c : ℂ)⁻¹ * kpLinearRootTrace hn K H c ε ρ x) := by
  let := D.topology
  obtain ⟨_, _, _, had, _, hh⟩ := h
  obtain ⟨a, b, ha, hb, he⟩ := hh x hx
  refine ⟨had, ?_⟩
  have eq : (∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
      (kpWeylDiscriminantFactor t : ℂ) * kpLinearCharacter ρ t *
        (ε.val (kpTwistedStarLiftRatio hn K H c x t) : ℂ)) =
      ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
      (kpWeylDiscriminantFactor t : ℂ) * b t *
        (ε.val (kpTwistedStarLiftRatio hn K H c x t) : ℂ) := by
    refine finsum_congr fun t => finsum_congr fun ht => ?_
    rw [kpLinearCharacter_eq (hb t ht)]
  rw [kpLinearRootTrace, eq, mul_left_comm, ← Complex.ofReal_inv, ← he,
    Complex.ofReal_inv, inv_mul_cancel_left₀ (kp_power_weight_ne_zero hx)]
  exact ha

end Block

private theorem lift_constant_inv_ne_zero [CharZero F] [NeZero n] (r : ℕ) (c : ℤ) :
    (kpCharacterLiftConstant F r n c : ℂ)⁻¹ ≠ 0 := by
  apply inv_ne_zero
  apply Complex.ofReal_ne_zero.mpr
  have hd : 0 < kpCenterDegree r n c := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast NeZero.ne n)
  have hav (m : ℕ) (hm : 0 < m) := (LocalField.residueNormalizedAbsoluteValue F).pos
    (show (m : F) ≠ 0 by exact_mod_cast hm.ne')
  unfold kpCharacterLiftConstant kpLocalDegreeFactor
  exact (mul_pos (mul_pos (by exact_mod_cast hd) (Real.rpow_pos_of_pos (hav _ hd) _))
    (Real.rpow_pos_of_pos (hav n (NeZero.pos n)) _)).ne'

open Classification (HasScalarCharacter)
open JacquetLanglands (IsEssentiallySquareIntegrable)

/-- The character identity and detection suffice for comparison of arbitrary
pairs of Levi modules, under the tensor and elliptic inputs. -/
def KPLeviTensorFromCharacters : Prop :=
  KPTensorStarTraceStatement → KPEllipticRootGeometry →
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    ∀ (r : ℕ) (B : BlockShape r) (hB : 0 < B.length),
    letI := (D r).topology
    ∀ (J : SmoothRep.{0, 0, 0} ℂ (B.Levi F))
      (Jt : KPGenuineLeviSmoothRep.{0, 0} (G r) (D r).topology ε B),
      (Nontrivial Jt.obj → ∃ (x : B.Levi F) (a : ℂ), (∀ i, IsRegularSemisimple (x i ^ n)) ∧
        a ≠ 0 ∧ HasKPLeviStarValue hn K H c (D r) ε B Jt x a) →
      (∀ x : B.Levi F, (∀ i, IsRegularSemisimple (x i ^ n)) →
      (Subsingleton J → HasKPLeviStarValue hn K H c (D r) ε B Jt x 0) ∧
      ∀ τ : ∀ i, SmoothRep.{0, 0, 0} ℂ (GeneralLinear (B.size i) F),
        Nonempty (J.representation.Equiv (FiniteTensor.externalSmoothObject τ).representation) →
        (∀ i, (τ i).representation.IsIrreducible) →
        HasKPLeviStarValue hn K H c (D r) ε B Jt x
          ((kpCharacterLiftConstant F r n c : ℂ)⁻¹ *
            ∏ i, kpLinearRootTrace hn (K (B.size i)) H c ε (τ i) (x i))) →
      (Subsingleton J → Subsingleton Jt.obj) ∧
      ∀ (τ : ∀ i, SmoothRep.{0, 0, 0} ℂ (GeneralLinear (B.size i) F))
        (χ : Fin B.length → Fˣ →* ℂˣ),
        Nonempty (J.representation.Equiv (FiniteTensor.externalSmoothObject τ).representation) →
        (∀ i, (τ i).representation.IsIrreducible ∧
          IsEssentiallySquareIntegrable (τ i).representation ∧
          HasScalarCharacter (τ i).representation GeneralLinear.scalar (χ i)) →
        (Nontrivial Jt.obj ↔ ∀ i, ∀ ζ : rootsOfUnity n F, χ i ζ = 1) ∧
        ∀ (σ : ∀ i, KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε)
          (ρ : ∀ i, SmoothRep.{0, 0, 0} ℂ (GeneralLinear (B.size i) F))
          (ξ : Fin B.length → Fˣ →* ℂˣ),
          (∀ i, IsEssentiallySquareIntegrable (ρ i).representation ∧
            HasScalarCharacter (ρ i).representation GeneralLinear.scalar (ξ i) ∧
            (∀ ζ : rootsOfUnity n F, ξ i ζ = 1) ∧
            IsKPCharacterLift hn (K (B.size i)) H c (D (B.size i)) ε
              (letI := (D (B.size i)).topology; (σ i).obj.representation) (ρ i).representation) →
          ∀ (ωt : Subgroup.center (G r).Extension →* ℂˣ)
            (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
              (G r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F)),
            IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε (fun i => K (B.size i)) H c
              m hA (fun i => D (B.size i)) hB σ ωt Jt →
            ∀ i, Nonempty ((τ i).representation.Equiv (ρ i).representation)

set_option maxHeartbeats 2600000 in
theorem kpLeviTensorFromCharacters : KPLeviTensorFromCharacters := by
  intro tensor geom F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r B hB J Jt hd hf
  let := (D r).topology
  change (_ → Subsingleton Jt.obj) ∧ _
  constructor
  · intro h0
    apply not_nontrivial_iff_subsingleton.mp
    intro hnt
    obtain ⟨x, a, hx, ha, hv⟩ := hd hnt
    exact ha (hv.unique ((hf x hx).1 h0))
  intro τ χ eq hτ
  let P (i : Fin B.length) (x : GeneralLinear (B.size i) F) := IsRegularSemisimple (x ^ n)
  let f (i : Fin B.length) := kpLinearRootTrace hn (K (B.size i)) H c ε (τ i)
  let a := (kpCharacterLiftConstant F r n c : ℂ)⁻¹
  have ha : a ≠ 0 := lift_constant_inv_ne_zero r c
  have hval (x : B.Levi F) (hx : ∀ i, P i (x i)) :
      HasKPLeviStarValue hn K H c (D r) ε B Jt x (a * ∏ i, f i (x i)) :=
    (hf x hx).2 τ eq (fun i => (hτ i).1)
  have hkill (hnt : Nontrivial Jt.obj) (i : Fin B.length) : ∀ z : rootsOfUnity n F, χ i z = 1 := by
    obtain ⟨x, u, hx, hu, hv⟩ := hd hnt
    rw [hv.unique (hval x hx)] at hu
    exact kpLinearRootTraceCancellation F n hζ hn hA H hH c hc ψ hψ ε (B.size i) (τ i) (χ i)
      (hτ i).2.2 (x i) (hx i) (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hu).2 i (Finset.mem_univ _))
  have hsep (i : Fin B.length) := kpEllipticRootTraceSeparation geom F n hζ hn hA H hH c hc ψ hψ ε
    (B.size i) (B.positive i) (τ i) (χ i) (hτ i).1 (hτ i).2.1 (hτ i).2.2
  constructor
  · refine ⟨hkill, fun hz => ?_⟩
    choose x hx hv using fun i => (hsep i (hz i)).1
    exact (hval x hx).nontrivial (mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun i _ => hv i))
  intro σ ρ ξ hlift ωt m hm i
  have hnt : Nontrivial Jt.obj := by
    obtain ⟨_, v, hv⟩ := hm.2.2
    exact ⟨_, 0, hv⟩
  obtain ⟨u, _, hu⟩ := tensor F n hζ hn hA H hH c hc ψ hψ D ε r B hB σ
    (fun j => (hlift j).2.2.2.1) ωt m Jt hm
  let g (j : Fin B.length) := kpLinearRootTrace hn (K (B.size j)) H c ε (ρ j)
  let k (j : Fin B.length) := (kpCharacterLiftConstant F (B.size j) n c : ℂ)⁻¹
  have hprod (x : B.Levi F) (hx : ∀ j, P j (x j)) :
      a * ∏ j, f j (x j) = (u * ∏ j, k j) * ∏ j, g j (x j) := by
    have hv := hu x (fun j => k j * g j (x j)) hx (fun j =>
      IsKPCharacterLift.blockStarValue (V := σ j) (ρ := ρ j) (hlift j).2.2.2 (x j) (hx j))
    rw [Finset.prod_mul_distrib, ← mul_assoc] at hv
    exact (hval x hx).unique hv
  obtain ⟨d, heq⟩ := proportional_factor P f g a (u * ∏ j, k j) ha
    (fun j => (hsep j (hkill hnt j)).1) hprod i
  exact (hsep i (hkill hnt i)).2 (ρ i) (ξ i) (hlift i).2.2.2.2.2.1
    (hlift i).1 (hlift i).2.1 (hlift i).2.2.1 d heq

end Langlands.KazhdanPatterson

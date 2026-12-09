import Langlands.Covering.KazhdanPatterson.KPDescendingLineSocle
import Langlands.Covering.KazhdanPatterson.KPSegmentSingletonCommutation
import Langlands.Covering.KazhdanPatterson.KPOneBlockMetaplecticTensor
import Langlands.Covering.KazhdanPatterson.CoverQuasicuspidalUnitarization
import Langlands.Covering.KazhdanPatterson.CoverInductionGrowth
import Langlands.Covering.KazhdanPatterson.CoverNormalizedInductionUnitarity
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductUnitarity
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof
import Langlands.Representation.SemisimpleIntertwining
import Langlands.Representation.Classification.UnitaryWeylRigidityProof

/-! # Tools for products of cuspidal lines: factorization, one-block factors, unitarity -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open CuspidalSupport.LeviAdmissibility (oneBlock)

attribute [local instance] trivialCoefficientAction

universe u

section Factor

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A morphism `f : A ⟶ C` whose range lies in the range of an injective morphism `g : B ⟶ C`
factors through `g`; the factor is injective when `f` is. -/
theorem SmoothRep.exists_factor_of_range_le {A B C : SmoothRep.{0, u, u} ℂ G} (f : A ⟶ C)
    (g : B ⟶ C) (hg : Function.Injective (SmoothRep.hom g))
    (hfg : ∀ a, ∃ b, SmoothRep.hom g b = SmoothRep.hom f a) :
    ∃ h : A ⟶ B, (∀ a, SmoothRep.hom g (SmoothRep.hom h a) = SmoothRep.hom f a) ∧
      (Function.Injective (SmoothRep.hom f) → Function.Injective (SmoothRep.hom h)) := by
  let e := LinearEquiv.ofInjective (SmoothRep.hom g).toLinearMap hg
  let fr : A →ₗ[ℂ] LinearMap.range (SmoothRep.hom g).toLinearMap :=
    (SmoothRep.hom f).toLinearMap.codRestrict _ (fun a => by
      obtain ⟨b, hb⟩ := hfg a
      exact ⟨b, hb⟩)
  let hl : A →ₗ[ℂ] B := e.symm.toLinearMap ∘ₗ fr
  have hgh : ∀ a, SmoothRep.hom g (hl a) = SmoothRep.hom f a := by
    intro a
    have h1 := e.apply_symm_apply (fr a)
    exact congrArg Subtype.val h1
  let h : A ⟶ B := SmoothRep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap
    A.representation B.representation hl (fun x a => by
      apply hg
      change SmoothRep.hom g (hl (A.representation x a)) =
        SmoothRep.hom g (B.representation x (hl a))
      rw [hgh, Representation.IntertwiningMap.isIntertwining,
        Representation.IntertwiningMap.isIntertwining, hgh]))
  refine ⟨h, hgh, fun hf a a' haa => hf ?_⟩
  rw [← hgh a, ← hgh a']
  exact congrArg (SmoothRep.hom g) haa

end Factor

section KPFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "GG" => fun s =>
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)

/-- An irreducible quasicuspidal genuine representation `ρ` has a real twist `ρ ν ^ s` that is
unitarizable, and then `ρ` has a central character of norm `|det| ^ (-s)`. -/
theorem exists_unitarizable_kpLineTwist {r : ℕ} (hr : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal ((GG) r) (D r) hn ρ.obj.representation) :
    ∃ (s : ℝ) (χ₀ : Subgroup.center ((GG) r).Extension →* ℂˣ),
      (letI := (D r).topology; ρ.obj.HasCentralCharacter χ₀) ∧
      (∀ z, ‖(χ₀ z : ℂ)‖ = (LocalField.residueNormalizedAbsoluteValue F
        (GeneralLinear.determinant (projection ((GG) r) z) : F)) ^ (-s)) ∧
      (letI := (D r).topology;
        IsUnitarizable (kpLineTwist H hn hA c hc ψ ε D s ρ).obj.representation) := by
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  obtain ⟨s, hs⟩ := exists_isUnitarizable_kpRealPowerTwist_of_isKPQuasicuspidal ((GG) r) (D r) hn
    hr ε ρ hirr hq
  obtain ⟨χ₀, hχ₀⟩ := exists_centralCharacter_of_irreducible_localCover ((GG) r) (D r) ρ.obj hirr
  refine ⟨s, χ₀, hχ₀, fun z => ?_, hs⟩
  have hct := kpLineTwist_hasCentralCharacter H hn hA c hc ψ ε D s ρ χ₀ hχ₀
  have : ρ.obj.representation.IsIrreducible := hirr
  have hnt := CuspidalSupport.nontrivial_of_isIrreducible ρ.obj.representation
  obtain ⟨v, hv⟩ := exists_ne (0 : ρ.obj)
  have h1 := UnitaryWeylRigidity.norm_eq_one_of_isUnitarizable hs (g := (z : ((GG) r).Extension)) (hct z) (v := v) hv
  rw [coe_kpLineTwistCentralCharacter, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  have hpos : 0 < LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) z) : F) :=
    AbsoluteValue.pos _ (Units.ne_zero _)
  rw [abs_of_nonneg (Real.rpow_nonneg hpos.le _)] at h1
  rw [Real.rpow_neg hpos.le]
  exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h1)

/-- The uniform shape with one block of size `d` is the one-block shape of rank `1 * d`. -/
theorem uniform_one_eq_oneBlock {d : ℕ} (hd : 0 < d) :
    BlockShape.uniform 1 d hd = oneBlock (1 * d) (Nat.mul_pos Nat.one_pos hd) := by
  unfold BlockShape.uniform oneBlock
  congr 1
  funext _
  exact (Nat.one_mul d).symm

omit [NeZero n] in
/-- A constant one-term family and its transport along an equality of ranks are heterogeneously equal. -/
theorem heq_const_rankCastRep {d t : ℕ} (h : d = t) (z : KPFamilyRep (KK) H c ε D d) :
    HEq (fun _ : Fin 1 => z) (fun _ : Fin 1 => rankCastRep (KK) H c ε D h z) := by
  subst h
  rfl

set_option maxHeartbeats 1600000 in
include hζ hH hψ in
/-- The uniform Jacquet module of the transport to rank `1 * d` of an irreducible `z` of rank
`d` is a metaplectic tensor product of the one-term family `(z)`. -/
theorem rankCastRep_uniformOne_tensor {d : ℕ} (hd : 0 < d) (z : KPFamilyRep (KK) H c ε D d)
    (hz : letI := (D d).topology; z.obj.IsIrreducible) :
    ∃ ω : Subgroup.center ((GG) (1 * d)).Extension →* ℂˣ,
      IsGenuineMetaplecticTensorProduct (BlockShape.uniform 1 d hd) n ((GG) (1 * d)) hn
        (D (1 * d)) ε (fun i => (KK) ((BlockShape.uniform 1 d hd).size i)) H c
        (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos Nat.one_pos hd)
          (BlockShape.uniform 1 d hd)) hA
        (fun i => D ((BlockShape.uniform 1 d hd).size i)) Nat.one_pos (fun _ => z) ω
        ((kpNormalizedJacquet ((GG) (1 * d)) (D (1 * d)) hn ε (BlockShape.uniform 1 d hd)).obj
          (rankCastRep (KK) H c ε D (Nat.one_mul d).symm z)) := by
  have hz' := rankCastRep_isIrreducible (KK) H c ε D (Nat.one_mul d).symm z hz
  let := (D (1 * d)).topology
  obtain ⟨ω, hω⟩ := exists_centralCharacter_of_irreducible_localCover ((GG) (1 * d)) (D (1 * d))
    (rankCastRep (KK) H c ε D (Nat.one_mul d).symm z).obj hz'
  exact ⟨ω, isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape (KK) hn H c ε D hA
    (Nat.mul_pos Nat.one_pos hd) (BlockShape.uniform 1 d hd) (uniform_one_eq_oneBlock hd) _
    (fun _ => rfl) Nat.one_pos (fun _ => z) _ (heq_const_rankCastRep H hn hA c hc ψ D ε _ z) hz' ω
    hω⟩

set_option maxHeartbeats 1600000 in
include hζ hH hψ in
/-- An irreducible `x` of rank `1 * d` whose uniform Jacquet module is a metaplectic tensor
product of the one-term family `(z)` is weakly equivalent to the transport of `z` to rank
`1 * d`. -/
theorem isKPWeaklyEquivalent_rankCastRep_of_uniformOne {d : ℕ} (hd : 0 < d)
    (z : KPFamilyRep (KK) H c ε D d) (hz : letI := (D d).topology; z.obj.IsIrreducible)
    (x : KPFamilyRep (KK) H c ε D (1 * d)) (hx : letI := (D (1 * d)).topology; x.obj.IsIrreducible)
    (mx : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform 1 d hd))
    (ωx : Subgroup.center ((GG) (1 * d)).Extension →* ℂˣ)
    (hJx : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 1 d hd) n ((GG) (1 * d)) hn
      (D (1 * d)) ε (fun i => (KK) ((BlockShape.uniform 1 d hd).size i)) H c mx hA
      (fun i => D ((BlockShape.uniform 1 d hd).size i)) Nat.one_pos (fun _ => z) ωx
      ((kpNormalizedJacquet ((GG) (1 * d)) (D (1 * d)) hn ε (BlockShape.uniform 1 d hd)).obj x)) :
    letI := (D (1 * d)).topology
    IsKPWeaklyEquivalent (inl ((GG) (1 * d))) (projection ((GG) (1 * d)))
      (D (1 * d)).continuous_projection (projection_inl ((GG) (1 * d))) n hn ε x
      (rankCastRep (KK) H c ε D (Nat.one_mul d).symm z) := by
  let := (D (1 * d)).topology
  obtain ⟨ω', hω'⟩ := exists_centralCharacter_of_irreducible_localCover ((GG) (1 * d))
    (D (1 * d)) x.obj hx
  have hxd := rankCastRep_isIrreducible (KK) H c ε D (Nat.one_mul d) x hx
  have hα : HEq (fun _ : Fin 1 => rankCastRep (KK) H c ε D (Nat.one_mul d) x)
      (fun _ : Fin 1 => x) := by
    have key : ∀ (t : ℕ) (h : 1 * d = t), HEq (fun _ : Fin 1 => rankCastRep (KK) H c ε D h x)
        (fun _ : Fin 1 => x) := by
      intro t h
      subst h
      rfl
    exact key _ _
  have h1 := isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape (KK) hn H c ε D hA
    (Nat.mul_pos Nat.one_pos hd) (BlockShape.uniform 1 d hd) (uniform_one_eq_oneBlock hd)
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos Nat.one_pos hd)
      (BlockShape.uniform 1 d hd)) (fun _ => rfl) Nat.one_pos
    (fun _ => rankCastRep (KK) H c ε D (Nat.one_mul d) x) x hα hx ω' hω'
  have hw : kpWeakClassOf hn (KK) H c D ε (rankCastRep (KK) H c ε D (Nat.one_mul d) x) hxd =
      kpWeakClassOf hn (KK) H c D ε z hz :=
    kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε
      (BlockShape.uniform 1 d hd) Nat.one_pos _ mx
      (fun _ => rankCastRep (KK) H c ε D (Nat.one_mul d) x) (fun _ => z) (fun _ => hxd)
      (fun _ => hz) ω' ωx _ h1 hJx ⟨0, Nat.one_pos⟩
  have hzc := rankCastRep_isIrreducible (KK) H c ε D (Nat.one_mul d).symm z hz
  refine (kpWeakClassOf_eq_iff (hn := hn) (K := KK) (H := H) (c := c) (D := D) (ε := ε)
    (s := 1 * d) hx hzc).mp ?_
  exact ((kpWeakClassOf_rankCastRep (hn := hn) (K := KK) (H := H) (c := c) (D := D) (ε := ε)
    (Nat.one_mul d) hx hxd).symm.trans hw).trans
    (kpWeakClassOf_rankCastRep (hn := hn) (K := KK) (H := H) (c := c) (D := D) (ε := ε)
      (Nat.one_mul d).symm hz hzc).symm

omit [NeZero n] in
/-- A product of admissible unitarizable factors is semisimple. -/
theorem IsKPInducedProduct.isSemisimpleRepresentation {r : ℕ} {B : BlockShape r}
    {hB : 0 < B.length}
    {π : ∀ i : Fin B.length, KPFamilyRep (KK) H c ε D (B.size i)}
    {ω : Subgroup.center ((GG) r).Extension →* ℂˣ} {P : KPFamilyRep (KK) H c ε D r}
    (hP : IsKPInducedProduct hn hA (KK) H c D ε B hB π ω P)
    (ha : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsAdmissible)
    (hu : ∀ i, letI := (D (B.size i)).topology; IsUnitarizable (π i).obj.representation) :
    letI := (D r).topology
    Representation.IsSemisimpleRepresentation P.obj.representation := by
  let := (D r).topology
  let := (D r).isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace ((GG) r).Extension := (D r).locallyCompactSpace
  let : NonarchimedeanGroup ((GG) r).Extension := (D r).nonarchimedeanGroup
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
  obtain ⟨hτa, ⟨bτ⟩⟩ := IsGenuineMetaplecticTensorProduct.admissible_and_isUnitarizable B n
    ((GG) r) hn (D r) ε (fun i => (KK) (B.size i)) H c m hA (fun i => D (B.size i)) hB π ha hu
    ω τ hτ
  have hIa := isAdmissible_kpNormalizedInduction ((GG) r) (D r) hn B ε τ hτa
  have hIu : IsUnitarizable ((kpNormalizedInduction ((GG) r) (D r) hn ε B).obj τ).obj.representation :=
    ⟨kpNormalizedInductionPositiveForm ((GG) r) (D r) hn B ε τ bτ⟩
  have hss := admissibleUnitarySemisimplicity ((GG) r).Extension
    (Aubert.General.compactOpenCofinal_of_nonarchimedean ((GG) r).Extension) _ _ hIa hIu
  exact Representation.isSemisimpleRepresentation_of_equiv hss
    (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e))

end KPFamily

end Langlands.KazhdanPatterson

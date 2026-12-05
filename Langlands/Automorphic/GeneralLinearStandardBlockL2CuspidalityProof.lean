import Langlands.Automorphic.GeneralLinearStandardBlockL2CuspidalityStatement
import Langlands.Automorphic.GroupSchemeParabolicL2ClosednessProof
import Langlands.Automorphic.GroupSchemeConstantTermConjugation
import Langlands.Automorphic.GeneralLinearParabolicCuspidalComparisonProof
import Langlands.Automorphic.GroupSchemeDynamicParabolicRadical
import Langlands.GroupScheme.GeneralLinearPermutationConjugation
import Langlands.GroupScheme.Dynamic.GeneralLinearOrbit
import Langlands.Global.AdelicSubgroupQuotientTransport
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # Standard block parabolics detect `L²` cuspidality of `GL_n`

Proof of `GeneralLinearStandardBlockL2CuspidalityStatement`. The radical of a proper rational
parabolic of `GL_n` is the inverse image of a block unipotent subgroup functor under a rational
inner automorphism. Conjugation by a rational point and by a permutation matrix moves the constant
term on the `L²` level by a left translation on the norm-one group. Sorting the weight makes it
antitone, and an antitone weight has the same block unipotent subgroup as the standard weight of
its set of drops. Haar measure is left invariant, so almost-everywhere vanishing passes along. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Opposite
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
  Langlands.Global.PositiveRealTorus Langlands.QuotientIntegration
  Langlands.Automorphic.GroupSchemeFunctions RestrictionSplitCentre

section Conjugation

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)

/-- The constant-term integrand over the rational quotient of a closed subgroup functor `U`
with compact rational quotient, at a norm-one point, of a function on the positive quotient. -/
def subgroupPositivePeriodIntegrand (U : SubgroupFunctor G)
    [IsClosed (AdelicSubgroupPoints.adelicPoints F G U : Set (AdelicGroupPoints F G))]
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G U)]
    (φ : PositiveRationalQuotient F G T i → ℂ) (g : normOneSubgroup F G) :
    AdelicSubgroupPoints.RationalQuotient F G U → ℂ :=
  periodIntegrand (rationalNormOneSubgroup F G)
    (AdelicSubgroupPoints.rationalSubgroup F G U)
    (AdelicSubgroupPoints.normOneInclusion F G U).toMonoidHom
    (AdelicSubgroupPoints.normOneInclusion_rational_mem F G U)
    1 (fun _ => rfl) (fun q => φ (normOneToPositiveQuotient F G T i q)) g

/-- The mass-one constant term along `U` at a norm-one point. -/
def subgroupPositivePeriod (U : SubgroupFunctor G)
    [IsClosed (AdelicSubgroupPoints.adelicPoints F G U : Set (AdelicGroupPoints F G))]
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G U)]
    (φ : PositiveRationalQuotient F G T i → ℂ) (g : normOneSubgroup F G) : ℂ :=
  ∫ q, subgroupPositivePeriodIntegrand F G T i U φ g q
    ∂AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G U

theorem subgroupPositivePeriodIntegrand_mk (U : SubgroupFunctor G)
    [IsClosed (AdelicSubgroupPoints.adelicPoints F G U : Set (AdelicGroupPoints F G))]
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G U)]
    (φ : PositiveRationalQuotient F G T i → ℂ) (g : normOneSubgroup F G)
    (n : AdelicSubgroupPoints.adelicPoints F G U) :
    subgroupPositivePeriodIntegrand F G T i U φ g
      (LeftCosetSpace.mk (AdelicSubgroupPoints.rationalSubgroup F G U) n) =
      φ (LeftCosetSpace.mk (positiveRationalSubgroup F G T i)
        ((n : AdelicGroupPoints F G) * (g : AdelicGroupPoints F G))) := by
  change (1 : ℂ)⁻¹ * _ = _
  rw [inv_one, one_mul]
  rfl

/-- The proper parabolic period is the subgroup period of its radical. -/
theorem properParabolicPositivePeriod_eq_subgroupPositivePeriod
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
    (P : ProperRationalParabolic G) (φ : PositiveRationalQuotient F G T i → ℂ)
    (g : normOneSubgroup F G) :
    properParabolicPositivePeriod F G hPD hG T i P φ g =
      subgroupPositivePeriod F G T i (properRationalParabolicRadicals hPD hG P) φ g :=
  rfl

/-- Equal subgroup functors have equal periods. -/
theorem subgroupPositivePeriod_congr (U V : SubgroupFunctor G)
    [IsClosed (AdelicSubgroupPoints.adelicPoints F G U : Set (AdelicGroupPoints F G))]
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G U)]
    [IsClosed (AdelicSubgroupPoints.adelicPoints F G V : Set (AdelicGroupPoints F G))]
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G V)]
    (h : U = V) (φ : PositiveRationalQuotient F G T i → ℂ) (g : normOneSubgroup F G) :
    subgroupPositivePeriod F G T i U φ g = subgroupPositivePeriod F G T i V φ g := by
  subst h
  rfl

/-- The rational point by which `innerIso g` conjugates, as a norm-one adelic point. -/
abbrev innerNormOnePoint (g : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) :
    normOneSubgroup F G :=
  rationalNormOne F G
    (G.constantPoint g ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F))))

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem innerNormOnePoint_val (g : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) :
    (innerNormOnePoint F G g : AdelicGroupPoints F G) = innerAdelicPoint F G g :=
  (innerAdelicPoint_eq_rational F G g).symm

/-- Periods along `V` and along its inverse image under the rational inner automorphism
`innerIso g` agree after left translation by the conjugating point. -/
theorem subgroupPositivePeriod_comap_innerIso
    (g : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (V : SubgroupFunctor G)
    [IsClosed (AdelicSubgroupPoints.adelicPoints F G V : Set (AdelicGroupPoints F G))]
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G V)]
    (U : SubgroupFunctor G)
    [IsClosed (AdelicSubgroupPoints.adelicPoints F G U : Set (AdelicGroupPoints F G))]
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G U)]
    (hU : U = V.comap (G.innerIso g).hom) (φ : PositiveRationalQuotient F G T i → ℂ)
    (x : normOneSubgroup F G) :
    subgroupPositivePeriod F G T i U φ x =
      subgroupPositivePeriod F G T i V φ (innerNormOnePoint F G g * x) := by
  subst hU
  unfold subgroupPositivePeriod
  rw [← AdelicSubgroupPoints.integral_comp_rationalQuotientIso F (G.innerIso g) V]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | _ n =>
    change subgroupPositivePeriodIntegrand F G T i _ φ x
        (LeftCosetSpace.mk (AdelicSubgroupPoints.rationalSubgroup F G _) n) =
      subgroupPositivePeriodIntegrand F G T i V φ _
        (LeftCosetSpace.mk (AdelicSubgroupPoints.rationalSubgroup F G V)
          (AdelicSubgroupPoints.adelicSubgroupIso F (G.innerIso g) V n))
    rw [subgroupPositivePeriodIntegrand_mk, subgroupPositivePeriodIntegrand_mk]
    congr 1
    have hn : ((AdelicSubgroupPoints.adelicSubgroupIso F (G.innerIso g) V n :
        AdelicSubgroupPoints.adelicPoints F G V) : AdelicGroupPoints F G) =
        innerAdelicPoint F G g * (n : AdelicGroupPoints F G) * (innerAdelicPoint F G g)⁻¹ :=
      affinePointsTarget_innerIso_hom F G g _
    have hmem : innerAdelicPoint F G g ∈ positiveRationalSubgroup F G T i := by
      rw [innerAdelicPoint_eq_rational]
      exact rationalSubgroup_le_positiveRationalSubgroup F G T i ⟨_, rfl⟩
    have key : ∀ y : AdelicGroupPoints F G,
        LeftCosetSpace.mk (positiveRationalSubgroup F G T i) (innerAdelicPoint F G g * y) =
          LeftCosetSpace.mk (positiveRationalSubgroup F G T i) y := fun y =>
      LeftCosetSpace.mk_subgroup_mul (positiveRationalSubgroup F G T i) ⟨_, hmem⟩ y
    have hprod : innerAdelicPoint F G g * (n : AdelicGroupPoints F G) *
        (innerAdelicPoint F G g)⁻¹ * (innerAdelicPoint F G g * (x : AdelicGroupPoints F G)) =
        innerAdelicPoint F G g * ((n : AdelicGroupPoints F G) * (x : AdelicGroupPoints F G)) := by
      group
    rw [hn, Subgroup.coe_mul, innerNormOnePoint_val, hprod]
    exact (key _).symm

/-- Almost-everywhere vanishing on the norm-one group is invariant under left translation. -/
theorem ae_eq_zero_comp_mul_left {f : normOneSubgroup F G → ℂ}
    (hf : f =ᵐ[(Measure.haar : Measure (normOneSubgroup F G))] 0) (a : normOneSubgroup F G) :
    (fun x => f (a * x)) =ᵐ[(Measure.haar : Measure (normOneSubgroup F G))] 0 := by
  have hmp : MeasurePreserving (a * ·)
      (Measure.haar : Measure (normOneSubgroup F G)) Measure.haar :=
    measurePreserving_mul_left (Measure.haar : Measure (normOneSubgroup F G)) a
  have h := hmp.quasiMeasurePreserving.ae hf
  exact h

end Conjugation

section Combinatorics

variable {n : ℕ}

/-- The positions `c` at which a weight on `Fin n` drops strictly from `c` to `c + 1`. -/
def weightDrops (e : Fin n → ℤ) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun c =>
    e ⟨c.val + 1, by have := c.isLt; omega⟩ < e ⟨c.val, by have := c.isLt; omega⟩

theorem mem_weightDrops {e : Fin n → ℤ} {c : Fin (n - 1)} :
    c ∈ weightDrops e ↔
      e ⟨c.val + 1, by have := c.isLt; omega⟩ < e ⟨c.val, by have := c.isLt; omega⟩ := by
  simp [weightDrops]

/-- A strict decrease of a weight between `a ≤ b` happens at some single step in between. -/
theorem exists_weightDrop_of_lt (e : Fin n → ℤ) :
    ∀ (k : ℕ) (a b : Fin n), b.val = a.val + k → e b < e a →
      ∃ c ∈ weightDrops e, a.val ≤ c.val ∧ c.val < b.val := by
  intro k
  induction k with
  | zero =>
    intro a b hab hlt
    have : a = b := Fin.ext (by omega)
    subst this
    exact absurd hlt (lt_irrefl _)
  | succ k ih =>
    intro a b hab hlt
    have hb : b.val - 1 < n := by omega
    let b' : Fin n := ⟨b.val - 1, hb⟩
    by_cases hstep : e b < e b'
    · refine ⟨⟨b.val - 1, by omega⟩, ?_, by simp; omega, by simp; omega⟩
      rw [mem_weightDrops]
      have h1 : (⟨b.val - 1 + 1, by omega⟩ : Fin n) = b := Fin.ext (by simp; omega)
      simp only [h1]
      exact hstep
    · obtain ⟨c, hc, hac, hcb⟩ := ih a b' (by simp [b']; omega)
        (lt_of_le_of_lt (not_lt.mp hstep) hlt)
      exact ⟨c, hc, hac, by simp [b'] at hcb; omega⟩

/-- For an antitone weight, the order between two coordinates is the order of the standard
block weights of its set of drops. -/
theorem le_iff_standardBlockWeight_weightDrops_le {e : Fin n → ℤ} (he : Antitone e)
    (a b : Fin n) :
    e a ≤ e b ↔
      standardBlockWeight (weightDrops e) a ≤ standardBlockWeight (weightDrops e) b := by
  unfold standardBlockWeight
  rw [neg_le_neg_iff, Nat.cast_le]
  rcases le_or_gt a b with hab | hba
  · have hmono : (weightDrops e).filter (fun c => c.val < a.val) ⊆
        (weightDrops e).filter (fun c => c.val < b.val) := by
      intro c hc
      simp only [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, lt_of_lt_of_le hc.2 hab⟩
    constructor
    · intro h
      apply Finset.card_le_card
      intro c hc
      simp only [Finset.mem_filter] at hc ⊢
      refine ⟨hc.1, ?_⟩
      by_contra hca
      push Not at hca
      have hdrop := (mem_weightDrops).mp hc.1
      have h1 : e b ≤ e ⟨c.val + 1, by have := c.isLt; omega⟩ :=
        he (show (⟨c.val + 1, _⟩ : Fin n) ≤ b from Fin.mk_le_mk.mpr (by omega))
      have h2 : e ⟨c.val, by have := c.isLt; omega⟩ ≤ e a :=
        he (show a ≤ (⟨c.val, _⟩ : Fin n) from Fin.mk_le_mk.mpr hca)
      have h3 : e b ≤ e a := he hab
      omega
    · intro h
      by_contra hlt
      push Not at hlt
      obtain ⟨c, hc, hac, hcb⟩ :=
        exists_weightDrop_of_lt e (b.val - a.val) a b (by have := Fin.le_def.mp hab; omega) hlt
      have hss : (weightDrops e).filter (fun c => c.val < a.val) ⊂
          (weightDrops e).filter (fun c => c.val < b.val) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hmono, fun heq => ?_⟩
        have : c ∈ (weightDrops e).filter (fun c => c.val < b.val) :=
          Finset.mem_filter.mpr ⟨hc, hcb⟩
        rw [← heq, Finset.mem_filter] at this
        omega
      exact absurd (Finset.card_lt_card hss) (not_lt.mpr h)
  · constructor
    · intro _
      apply Finset.card_le_card
      intro c hc
      simp only [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, lt_trans hc.2 hba⟩
    · intro _
      exact he hba.le

/-- Block unipotent subgroup functors only depend on the order relation of the weights. -/
theorem blockUnipotent_congr (R : CommRingCat.{u}) {v w : Fin n → ℤ}
    (h : ∀ a b, v a ≤ v b ↔ w a ≤ w b) :
    GroupScheme.GeneralLinear.blockUnipotent (Fin n) R v =
      GroupScheme.GeneralLinear.blockUnipotent (Fin n) R w := by
  ext T x
  rw [GroupScheme.GeneralLinear.mem_blockUnipotent, GroupScheme.GeneralLinear.mem_blockUnipotent]
  exact forall_congr' fun a => forall_congr' fun b => imp_congr_left (h a b)

/-- A weight with a strict increase gives a proper block parabolic over a field. -/
theorem blockParabolic_ne_top_of_lt (K : Type u) [Field K] {e : Fin n → ℤ} {a b : Fin n}
    (hab : e a < e b) :
    GroupScheme.GeneralLinear.blockParabolic (Fin n) (CommRingCat.of K) e ≠ ⊤ := by
  have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
  let T : Over (Spec (CommRingCat.of K)) := Over.mk (𝟙 (Spec (CommRingCat.of K)))
  let : Nontrivial Γ(T.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  let t : Matrix.TransvectionStruct (Fin n) Γ(T.left, ⊤) := ⟨a, b, hne, 1⟩
  let g : GL (Fin n) Γ(T.left, ⊤) := ⟨t.toMatrix, t.inv.toMatrix, t.mul_inv, t.inv_mul⟩
  let x := (GroupScheme.GeneralLinear.pointsEquiv (Fin n) (CommRingCat.of K) T).symm g
  intro htop
  have hx : x ∈ (GroupScheme.GeneralLinear.blockParabolic (Fin n)
      (CommRingCat.of K) e).carrier T := by
    rw [htop]
    exact Subgroup.mem_top _
  have hzero := (GroupScheme.GeneralLinear.mem_blockParabolic e).mp hx a b hab
  rw [show GroupScheme.GeneralLinear.pointsEquiv (Fin n) (CommRingCat.of K) T x = g from
    (GroupScheme.GeneralLinear.pointsEquiv (Fin n) (CommRingCat.of K) T).apply_symm_apply g]
    at hzero
  have hone : (1 : Γ(T.left, ⊤)) = 0 := by
    change t.toMatrix a b = 0 at hzero
    simp [t, Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
      Matrix.one_apply_ne hne] at hzero
  exact one_ne_zero hone

end Combinatorics

section Main

private local instance glIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance glLocallyOfFiniteType (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "RF" => CommRingCat.of F

/-- If the periods of `φ` along the standard block parabolics of all ordered block shapes vanish
almost everywhere, then so do its periods along all proper rational parabolics of `GL_n`. -/
theorem properParabolicPositivePeriod_ae_eq_zero_of_standardBlock
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ GLG)
    (φ : PositiveRationalQuotient F GLG T i → ℂ)
    (hφ : ∀ (B : GeneralLinear.BlockShape n) (Q : ProperRationalParabolic GLG),
      Q.val.val = GroupScheme.GeneralLinear.blockParabolic (Fin n) RF
        (standardBlockWeight B.cuts) →
      properParabolicPositivePeriod F GLG parabolicDynamic
          (isConnectedReductive_generalLinear F (Fin n)) T i Q φ
        =ᵐ[(Measure.haar : Measure (normOneSubgroup F GLG))] 0)
    (P : ProperRationalParabolic GLG) :
    properParabolicPositivePeriod F GLG parabolicDynamic
        (isConnectedReductive_generalLinear F (Fin n)) T i P φ
      =ᵐ[(Measure.haar : Measure (normOneSubgroup F GLG))] 0 := by
  have hG := isConnectedReductive_generalLinear F (Fin n)
  obtain ⟨g, e, ⟨a, b, hab⟩, hU⟩ :=
    exists_properRationalParabolicRadicals_eq_comap parabolicDynamic hG P
  let τ : Equiv.Perm (Fin n) := Tuple.sort (fun k => -e k)
  let e' : Fin n → ℤ := fun k => e (τ k)
  have he' : Antitone e' := by
    intro k l hkl
    have h := Tuple.monotone_sort (fun k => -e k) hkl
    exact neg_le_neg_iff.mp h
  let B : GeneralLinear.BlockShape n := (GeneralLinear.BlockShape.cutEquiv n).symm (weightDrops e')
  have hBs : B.cuts = weightDrops e' := GeneralLinear.BlockShape.cuts_cutEquiv_symm _
  have hww : ∀ k l, e' k ≤ e' l ↔
      standardBlockWeight B.cuts k ≤ standardBlockWeight B.cuts l := by
    intro k l
    rw [hBs]
    exact le_iff_standardBlockWeight_weightDrops_le he' k l
  have hwlt : standardBlockWeight B.cuts (τ.symm a) < standardBlockWeight B.cuts (τ.symm b) := by
    have h1 : e' (τ.symm a) < e' (τ.symm b) := by
      simp only [e', Equiv.apply_symm_apply]
      exact hab
    by_contra hcon
    exact absurd ((hww _ _).mpr (not_lt.mp hcon)) (not_le.mpr h1)
  let χ := GroupScheme.GeneralLinear.diagonalCocharacter (Fin n) RF (standardBlockWeight B.cuts)
  have hpar : Dynamic.parabolic χ =
      GroupScheme.GeneralLinear.blockParabolic (Fin n) RF (standardBlockWeight B.cuts) :=
    GroupScheme.GeneralLinear.parabolic_diagonalCocharacter (Fin n) RF _
  let Q : ProperRationalParabolic GLG := ⟨dynamicParabolicFunctor parabolicDynamic hG χ, by
    change Dynamic.parabolic χ ≠ ⊤
    rw [hpar]
    exact blockParabolic_ne_top_of_lt F hwlt⟩
  have hQrad : properRationalParabolicRadicals parabolicDynamic hG Q =
      GroupScheme.GeneralLinear.blockUnipotent (Fin n) RF (standardBlockWeight B.cuts) :=
    (rationalParabolicRadical_dynamic parabolicDynamic hG χ).trans
      (GroupScheme.GeneralLinear.unipotent_diagonalCocharacter (Fin n) RF _)
  have hBw : GroupScheme.GeneralLinear.blockUnipotent (Fin n) RF e' =
      GroupScheme.GeneralLinear.blockUnipotent (Fin n) RF (standardBlockWeight B.cuts) :=
    blockUnipotent_congr RF hww
  have hτ : GroupScheme.GeneralLinear.blockUnipotent (Fin n) RF e =
      (GroupScheme.GeneralLinear.blockUnipotent (Fin n) RF e').comap
        ((GLG).innerIso (GroupScheme.GeneralLinear.permPoint RF τ.symm)).hom :=
    GroupScheme.GeneralLinear.blockUnipotent_eq_comap_innerIso_permPoint fun _ => rfl
  have : IsClosed (AdelicSubgroupPoints.adelicPoints F GLG
      (GroupScheme.GeneralLinear.blockUnipotent (Fin n) RF e') : Set (AdelicGroupPoints F GLG)) :=
    GeneralLinearBlockSemidirect.isClosed_adelicPoints_blockUnipotent F e'
  have : IsClosed (AdelicSubgroupPoints.adelicPoints F GLG
      (GroupScheme.GeneralLinear.blockUnipotent (Fin n) RF e) : Set (AdelicGroupPoints F GLG)) :=
    GeneralLinearBlockSemidirect.isClosed_adelicPoints_blockUnipotent F e
  have : CompactSpace (AdelicSubgroupPoints.RationalQuotient F GLG
      (GroupScheme.GeneralLinear.blockUnipotent (Fin n) RF e')) := by
    rw [hBw, ← hQrad]
    infer_instance
  have : CompactSpace (AdelicSubgroupPoints.RationalQuotient F GLG
      (GroupScheme.GeneralLinear.blockUnipotent (Fin n) RF e)) := by
    rw [hτ]
    exact AdelicSubgroupPoints.rationalQuotientCompactSpace_comap F _ _
  have hpt : ∀ x, properParabolicPositivePeriod F GLG parabolicDynamic hG T i P φ x =
      properParabolicPositivePeriod F GLG parabolicDynamic hG T i Q φ
        (innerNormOnePoint F GLG (GroupScheme.GeneralLinear.permPoint RF τ.symm) *
          (innerNormOnePoint F GLG g * x)) := by
    intro x
    rw [properParabolicPositivePeriod_eq_subgroupPositivePeriod,
      subgroupPositivePeriod_comap_innerIso F GLG T i g
        (GroupScheme.GeneralLinear.blockUnipotent (Fin n) RF e) _ hU,
      subgroupPositivePeriod_comap_innerIso F GLG T i _
        (GroupScheme.GeneralLinear.blockUnipotent (Fin n) RF e') _ hτ,
      properParabolicPositivePeriod_eq_subgroupPositivePeriod]
    exact subgroupPositivePeriod_congr F GLG T i _ _ (hBw.trans hQrad.symm) φ _
  have h1 := ae_eq_zero_comp_mul_left F GLG (hφ B Q hpar)
    (innerNormOnePoint F GLG (GroupScheme.GeneralLinear.permPoint RF τ.symm))
  have h2 := ae_eq_zero_comp_mul_left F GLG h1 (innerNormOnePoint F GLG g)
  rw [show properParabolicPositivePeriod F GLG parabolicDynamic hG T i P φ = _ from funext hpt]
  exact h2

/-- **Standard block parabolics detect `L²` cuspidality of `GL_n`.** -/
theorem generalLinearStandardBlockL2Cuspidality :
    GeneralLinearStandardBlockL2CuspidalityStatement := by
  intro F _ _ _ r y hy
  have hG := isConnectedReductive_generalLinear F (Fin (r + 1))
  rw [mem_canonicalFullAEL2CuspidalSubmodule_iff]
  intro P
  refine ⟨?_, properParabolicPositivePeriod_ae_eq_zero_of_standardBlock _ _ _
    (fun B Q hQ => hy B Q hQ) P⟩
  have := canonical_finiteIndex F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) hG
  have := normOneHaar_isMulRightInvariant_of_connectedReductive F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) hG
  obtain ⟨I, hI, ⟨e⟩⟩ := (isSplitComponent_canonicalComponent F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))).1.1.1
  let := Fintype.ofFinite I
  exact ((groupSchemeParabolicL2Closedness F _ parabolicDynamic hG _ _
    (canonical_characterRestrict_injective F _ centralSplitTorusCharacter hG) I e
    (isSplitComponent_canonicalComponent F _).1.2).1 P _).1

end Main

example : GeneralLinearStandardBlockL2CuspidalityStatement :=
  generalLinearStandardBlockL2Cuspidality

end Langlands.Automorphic.DiscreteHeckeIsolation

import Langlands.Global.EvenOrthogonalGroupScheme
import Langlands.GroupScheme.FormIsometryLeviProjection
import Langlands.Global.AdelicIntertwiningOperator
import Langlands.Global.AdelicWeylFamilyCounting

/-!
# Levi projections and same-Levi global intertwining operators for even orthogonal groups

Let `G = groupScheme K m d sl` be the isometry group scheme of the Gram matrix
`EvenOrthogonal.MatrixModel.gramUnit m d` (the quasi-split `SO_{2m+2}` for `sl = True`, the full
orthogonal group for `sl = False`). For cuts `c`, the standard parabolic, Levi and unipotent
subgroup schemes are the block subgroup schemes of the weights
`ClassicalMatrixModel.cutWeight .sp (m + 1) c.widen` (flags without wing).

The weights of a standard parabolic are compatible with the Gram matrix: the Gram matrix pairs
`i` with `pairPerm m i`, which is the reversed index away from the two middle coordinates and
fixes them, and the widened labels are self-dual and vanish on the middle coordinates. So the
standard parabolic is the dynamic parabolic of the diagonal cocharacter of these weights, and the
Levi projection onto the standard Levi is the limit at zero (`standardLeviProjection`).

As for split `Sp_{2n}` and `SO_{2n+1}` (module `Langlands.Global.SplitBCSameLeviIntertwining`),
the standard Levi `M` lies in the block parabolic of every *chamber weight*: weights compatible
with the Gram matrix whose level sets are those of the standard weights. These parabolics have
Levi component `M`. The module gives the inclusions `M ⟶ P ⟶ G`, the unipotent radical, the
Levi projection `P ⟶ M`, and the Library's adelic integral with Weyl element `1` for
comparison with the same-Levi operators of Arthur's §2.3. The full orthogonal version
extends the construction to the auxiliary isometry group.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.EvenOrthogonalGroupScheme

open _root_.Langlands.Global _root_.Langlands.GroupScheme _root_.Langlands.Endoscopy
open _root_.Langlands.GroupScheme.GeneralLinear _root_.Langlands.Global.AdelicGroupPoints
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel (Coord)

variable (K : Type u) [Field K] [NeZero (2 : K)] (m : ℕ) (d : Kˣ) (sl : Prop) [Decidable sl]

/-! ### The Levi projection of a standard parabolic -/

omit [Decidable sl] in
/-- The weights of a standard parabolic (flag without wing) are compatible with the Gram
matrix of `groupScheme K m d sl`. -/
theorem isFormWeight_cutWeight (c : EvenOrthogonal.Cuts m) :
    FormIsometry.IsFormWeight (R := CommRingCat.of K) (gram K m d) sl
      (ClassicalMatrixModel.cutWeight .sp (m + 1) c.widen) := by
  refine ⟨fun i j hij => ?_, fun _ => ?_⟩
  · have hi : i = EvenOrthogonal.MatrixModel.pairPerm m j := by
      by_contra h
      apply hij
      simp [gram, EvenOrthogonal.MatrixModel.gramUnit, SelfDualBlocks.monomial_apply, h]
    subst hi
    simp only [ClassicalMatrixModel.cutWeight]
    by_cases h1 : j = EvenOrthogonal.MatrixModel.mid m
    · subst h1
      rw [EvenOrthogonal.MatrixModel.pairPerm_mid, EvenOrthogonal.MatrixModel.cutLabel_widen_mid]
      ring
    by_cases h2 : j = EvenOrthogonal.MatrixModel.mid' m
    · subst h2
      rw [EvenOrthogonal.MatrixModel.pairPerm_mid', EvenOrthogonal.MatrixModel.cutLabel_widen_mid']
      ring
    rw [EvenOrthogonal.MatrixModel.pairPerm_of_ne h1 h2,
      SplitBC.cutLabel_isSelfDual (b := .sp) c.widen j]
    ring
  · have h := Equiv.sum_comp Fin.revPerm (ClassicalMatrixModel.cutWeight .sp (m + 1) c.widen)
    simp only [Fin.revPerm_apply, ClassicalMatrixModel.cutWeight, Finset.sum_neg_distrib] at h
    have h2 : ∑ x : SplitBC.Index .sp (m + 1), SplitBC.cutLabel .sp c.widen x.rev =
        -∑ x : SplitBC.Index .sp (m + 1), SplitBC.cutLabel .sp c.widen x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => SplitBC.cutLabel_isSelfDual c.widen x
    simp only [ClassicalMatrixModel.cutWeight, Finset.sum_neg_distrib, neg_eq_zero]
    linarith

/-- The Levi projection of the standard parabolic subgroup scheme of the cuts `c` onto its
standard Levi subgroup scheme. -/
def standardLeviProjection (c : EvenOrthogonal.Cuts m) :
    standardParabolic K m d sl c ⟶ standardLevi K m d sl c :=
  FormIsometry.leviProjection (isFormWeight_cutWeight K m d sl c)

/-- The Levi projection restricts to the identity on the standard Levi subgroup scheme. -/
theorem standardLeviHom_comp_standardLeviProjection (c : EvenOrthogonal.Cuts m) :
    standardLeviHom K m d sl c ≫ standardLeviProjection K m d sl c = 𝟙 _ :=
  FormIsometry.leviHom_comp_leviProjection _

/-! ### Chamber weights and their parabolics -/

/-- Weights `e` are *chamber weights* for the cuts `c`: they are compatible with the Gram matrix
of `groupScheme K m d sl` and have the same level sets as the standard weights. -/
def IsChamberWeight (c : EvenOrthogonal.Cuts m) (e : Coord m → ℤ) : Prop :=
  FormIsometry.IsFormWeight (R := CommRingCat.of K) (gram K m d) sl e ∧
    ∀ i j, e i = e j ↔ ClassicalMatrixModel.cutWeight .sp (m + 1) c.widen i =
      ClassicalMatrixModel.cutWeight .sp (m + 1) c.widen j

omit [Decidable sl] in
/-- The standard weights are chamber weights. -/
theorem isChamberWeight_cutWeight (c : EvenOrthogonal.Cuts m) :
    IsChamberWeight K m d sl c (ClassicalMatrixModel.cutWeight .sp (m + 1) c.widen) :=
  ⟨isFormWeight_cutWeight K m d sl c, fun _ _ => Iff.rfl⟩

/-- Intersection with the GL block parabolic of weights `e`. -/
abbrev chamberParabolic (e : Coord m → ℤ) : GroupScheme (Spec (CommRingCat.of K)) :=
  FormIsometry.parabolic (R := CommRingCat.of K) (gram K m d) sl e

/-- Its closed inclusion into `groupScheme K m d sl`. -/
abbrev chamberParabolicHom (e : Coord m → ℤ) :
    chamberParabolic K m d sl e ⟶ groupScheme K m d sl :=
  FormIsometry.parabolicHom _ _ _

/-- Intersection with the GL block unipotent subgroup, giving the unipotent radical
for compatible chamber weights. -/
abbrev chamberUnipotent (e : Coord m → ℤ) : GroupScheme (Spec (CommRingCat.of K)) :=
  FormIsometry.unipotent (R := CommRingCat.of K) (gram K m d) sl e

/-- Its closed inclusion into the block parabolic. -/
abbrev chamberUnipotentHom (e : Coord m → ℤ) :
    chamberUnipotent K m d sl e ⟶ chamberParabolic K m d sl e :=
  FormIsometry.unipotentHom _ _ _

instance isAffine_chamberParabolic (e : Coord m → ℤ) :
    IsAffine (chamberParabolic K m d sl e).X.left := by
  change IsAffine (Spec _)
  infer_instance

instance isAffine_chamberUnipotent (e : Coord m → ℤ) :
    IsAffine (chamberUnipotent K m d sl e).X.left := by
  change IsAffine (Spec _)
  infer_instance

instance isClosedImmersion_chamberParabolicHom (e : Coord m → ℤ) :
    IsClosedImmersion (chamberParabolicHom K m d sl e).hom.hom.left :=
  Corepresented.isClosedImmersion_cutHom _

instance isClosedImmersion_chamberUnipotentHom (e : Coord m → ℤ) :
    IsClosedImmersion (chamberUnipotentHom K m d sl e).hom.hom.left :=
  Corepresented.isClosedImmersion_cutHom _

instance isClosedImmersion_chamberUnipotentHom_comp (e : Coord m → ℤ) :
    IsClosedImmersion
      (chamberUnipotentHom K m d sl e ≫ chamberParabolicHom K m d sl e).hom.hom.left :=
  inferInstanceAs (IsClosedImmersion ((chamberUnipotentHom K m d sl e).hom.hom.left ≫
    (chamberParabolicHom K m d sl e).hom.hom.left))

instance isAffine_groupScheme' : IsAffine (groupScheme K m d sl).X.left :=
  FormIsometry.isAffine_groupScheme _ _

instance locallyOfFiniteType_groupScheme : LocallyOfFiniteType (groupScheme K m d sl).X.hom := by
  have : Smooth (GeneralLinear.groupScheme (Coord m) (CommRingCat.of K)).X.hom :=
    GeneralLinear.smoothStatement _ _
  have := Corepresented.isClosedImmersion_cutHom
    (FormIsometry.isCutOutBy (R := CommRingCat.of K) (gram K m d) sl)
  rw [← Over.w (FormIsometry.inclusion (R := CommRingCat.of K) (gram K m d) sl).hom.hom]
  infer_instance

variable {K m d sl}

/-- A homomorphism of group schemes is determined by its composite with a monomorphism. -/
private theorem ext_of_comp_mono {S : Scheme.{u}} {A B C : GroupScheme S} {f g : A ⟶ B}
    (j : B ⟶ C) [Mono j.hom.hom] (h : f ≫ j = g ≫ j) : f = g := by
  apply (Grp.forget (Over S)).map_injective
  apply (cancel_mono j.hom.hom).mp
  exact congrArg (fun f => f.hom.hom) h

omit [NeZero (2 : K)] [Decidable sl] in
/-- The block Levi subgroup functor of `GL` depends only on the level sets of the weights. -/
private theorem blockLevi_eq {e e' : Coord m → ℤ} (h : ∀ i j, e i = e j ↔ e' i = e' j) :
    blockLevi (Coord m) (CommRingCat.of K) e = blockLevi (Coord m) (CommRingCat.of K) e' := by
  ext T x
  rw [mem_blockLevi, mem_blockLevi]
  exact forall_congr' fun i => forall_congr' fun j => imp_congr_left (not_congr (h i j))

variable {c : EvenOrthogonal.Cuts m} {e : Coord m → ℤ}

/-- The standard Levi lies in the block parabolic of every chamber weight. -/
theorem range_standardLevi_le (he : IsChamberWeight K m d sl c e) :
    SubgroupFunctor.range (standardLeviHom K m d sl c ≫ standardParabolicHom K m d sl c) ≤
      SubgroupFunctor.range (chamberParabolicHom K m d sl e) := by
  change SubgroupFunctor.range (FormIsometry.leviHom _ _ _ ≫ FormIsometry.parabolicHom _ _ _) ≤
    SubgroupFunctor.range (FormIsometry.parabolicHom _ _ _)
  rw [FormIsometry.range_leviHom_comp_parabolicHom, FormIsometry.range_parabolicHom]
  intro T x hx
  rw [SubgroupFunctor.mem_comap, mem_blockParabolic]
  rw [SubgroupFunctor.mem_comap, mem_blockLevi] at hx
  exact fun i j hij => hx i j fun h => hij.ne ((he.2 i j).2 h)

/-- The closed inclusion of the standard Levi `M` into the block parabolic of a chamber
weight. -/
def chamberLeviHom (he : IsChamberWeight K m d sl c e) :
    standardLevi K m d sl c ⟶ chamberParabolic K m d sl e :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE
    (F := SubgroupFunctor.range (chamberParabolicHom K m d sl e))
    (i := chamberParabolicHom K m d sl e) ⟨FormIsometry.mono_parabolicHom, rfl⟩ _
    (range_standardLevi_le he)

/-- The inclusion of `M` into the chamber parabolic followed by the inclusion into `G` is the
inclusion of `M` into `G`. -/
@[reassoc]
theorem chamberLeviHom_comp (he : IsChamberWeight K m d sl c e) :
    chamberLeviHom he ≫ chamberParabolicHom K m d sl e =
      standardLeviHom K m d sl c ≫ standardParabolicHom K m d sl c :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _

/-- For the standard weights, the inclusion is the standard Levi inclusion. -/
theorem chamberLeviHom_cutWeight :
    chamberLeviHom (isChamberWeight_cutWeight K m d sl c) = standardLeviHom K m d sl c :=
  ext_of_comp_mono (standardParabolicHom K m d sl c) (chamberLeviHom_comp _)

instance mono_chamberLeviHom (he : IsChamberWeight K m d sl c e) :
    Mono (chamberLeviHom he).hom.hom := by
  have h : (chamberLeviHom he).hom.hom ≫ (chamberParabolicHom K m d sl e).hom.hom =
      (standardLeviHom K m d sl c ≫ standardParabolicHom K m d sl c).hom.hom :=
    congrArg (fun f => f.hom.hom) (chamberLeviHom_comp he)
  have : Mono ((chamberLeviHom he).hom.hom ≫ (chamberParabolicHom K m d sl e).hom.hom) := by
    rw [h]
    exact FormIsometry.mono_leviHom_comp_parabolicHom
  exact mono_of_mono _ (chamberParabolicHom K m d sl e).hom.hom

/-- The block Levi of a chamber weight, as a subgroup scheme of `G`, is the standard Levi. -/
private theorem range_levi_eq (he : IsChamberWeight K m d sl c e) :
    SubgroupFunctor.range (FormIsometry.leviHom (R := CommRingCat.of K) (gram K m d) sl e ≫
        FormIsometry.parabolicHom _ _ _) =
      SubgroupFunctor.range (standardLeviHom K m d sl c ≫ standardParabolicHom K m d sl c) := by
  change _ = SubgroupFunctor.range (FormIsometry.leviHom _ _ _ ≫ FormIsometry.parabolicHom _ _ _)
  rw [FormIsometry.range_leviHom_comp_parabolicHom, FormIsometry.range_leviHom_comp_parabolicHom,
    blockLevi_eq he.2]

/-- The identification of the block Levi of a chamber weight with the standard Levi. -/
private def leviToStandard (he : IsChamberWeight K m d sl c e) :
    FormIsometry.levi (R := CommRingCat.of K) (gram K m d) sl e ⟶ standardLevi K m d sl c :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE
    (F := SubgroupFunctor.range (standardLeviHom K m d sl c ≫ standardParabolicHom K m d sl c))
    (i := standardLeviHom K m d sl c ≫ standardParabolicHom K m d sl c)
    ⟨FormIsometry.mono_leviHom_comp_parabolicHom, rfl⟩ _ (range_levi_eq he).le

private theorem leviToStandard_comp (he : IsChamberWeight K m d sl c e) :
    leviToStandard he ≫ standardLeviHom K m d sl c ≫ standardParabolicHom K m d sl c =
      FormIsometry.leviHom _ _ _ ≫ FormIsometry.parabolicHom _ _ _ :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _

/-- The Levi projection of the block parabolic of a chamber weight onto the standard Levi `M`:
the block diagonal part of a matrix. -/
def chamberLeviProjection (he : IsChamberWeight K m d sl c e) :
    chamberParabolic K m d sl e ⟶ standardLevi K m d sl c :=
  FormIsometry.leviProjection he.1 ≫ leviToStandard he

/-- The Levi projection is a retraction of the inclusion of `M`. -/
theorem chamberLeviHom_comp_chamberLeviProjection (he : IsChamberWeight K m d sl c e) :
    chamberLeviHom he ≫ chamberLeviProjection he = 𝟙 _ := by
  -- `M` lies in the block Levi of `e`
  let k : standardLevi K m d sl c ⟶ FormIsometry.levi (R := CommRingCat.of K) (gram K m d) sl e :=
    SubgroupFunctor.IsRepresentedBy.liftOfLE
      (F := SubgroupFunctor.range (FormIsometry.leviHom (R := CommRingCat.of K) (gram K m d) sl e ≫
        FormIsometry.parabolicHom _ _ _))
      (i := FormIsometry.leviHom (R := CommRingCat.of K) (gram K m d) sl e ≫
        FormIsometry.parabolicHom _ _ _)
      ⟨FormIsometry.mono_leviHom_comp_parabolicHom, rfl⟩ _ (range_levi_eq he).ge
  have hk : k ≫ FormIsometry.leviHom _ _ _ ≫ FormIsometry.parabolicHom _ _ _ =
      standardLeviHom K m d sl c ≫ standardParabolicHom K m d sl c :=
    SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _
  have hk' : k ≫ FormIsometry.leviHom _ _ _ = chamberLeviHom he :=
    ext_of_comp_mono (chamberParabolicHom K m d sl e)
      (by rw [Category.assoc, hk, chamberLeviHom_comp])
  have hks : k ≫ leviToStandard he = 𝟙 _ :=
    ext_of_comp_mono (standardLeviHom K m d sl c ≫ standardParabolicHom K m d sl c)
      (by rw [Category.assoc, leviToStandard_comp, hk, Category.id_comp])
  rw [← hk', chamberLeviProjection, Category.assoc, ← Category.assoc (FormIsometry.leviHom _ _ _),
    FormIsometry.leviHom_comp_leviProjection, Category.id_comp, hks]

/-- With the Weyl element `1` and the identity of `M`, the parabolics of two chamber weights
form a Weyl conjugation in the sense of the Library's adelic intertwining operators. -/
theorem isWeylConjugation_chamber {e' : Coord m → ℤ} (he : IsChamberWeight K m d sl c e)
    (he' : IsChamberWeight K m d sl c e') :
    IsWeylConjugation (chamberParabolicHom K m d sl e) (chamberLeviHom he)
      (chamberParabolicHom K m d sl e') (chamberLeviHom he')
      (1 : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (groupScheme K m d sl).X) (𝟙 _) :=
  ⟨inferInstance, by
    rw [innerIso_one_inv, Category.id_comp, Category.comp_id, chamberLeviHom_comp,
      chamberLeviHom_comp]⟩

variable [NumberField K]

/-- **Same-Levi global intertwining operator.** For chamber weights `e` and `e'` of the cuts `c`
(parabolics `P` and `P'` of `G = groupScheme K m d sl` with the common Levi
`M = standardLevi K m d sl c`), a compact subgroup `𝒦 ≤ G(𝔸_K)` with `P(𝔸)𝒦 = P'(𝔸)𝒦 = G(𝔸)`
(`hK`, `hK'`), a function `φ` on `G(𝔸_K)` and `λ ∈ X^*(P) ⊗ ℂ`, this evaluates the
Library's `IsIwasawaCompact.intertwiningOperator` at `g` with Weyl element
`1`, Levi isomorphism `𝟙 M`, the unipotent radicals of `P` and `P'` and the Levi projection of
`P'`, i.e. `m_{P'}(g)^{-λ'} ∫_{(N_{P'}(K) ∩ N_P(𝔸)) \ N_{P'}(𝔸)} φ_λ(n g) dn`, where `λ'` is `λ`
transported to `X^*(P') ⊗ ℂ` through `M` and the Haar measure on `N_{P'}(𝔸)` gives
`N_{P'}(K) \ N_{P'}(𝔸)` volume `1`. It uses `Quotient.out` and is zero for nonintegrable
inputs. Comparison with Arthur's continued operator requires induced automorphic sections
and compatible measures. -/
def sameLeviIntertwiningOperator {e' : Coord m → ℤ} (he : IsChamberWeight K m d sl c e)
    (he' : IsChamberWeight K m d sl c e')
    {𝒦 : Subgroup (AdelicGroupPoints K (groupScheme K m d sl))}
    (hK : IsIwasawaCompact (chamberParabolicHom K m d sl e) 𝒦)
    (hK' : IsIwasawaCompact (chamberParabolicHom K m d sl e') 𝒦)
    (φ : AdelicGroupPoints K (groupScheme K m d sl) → ℂ)
    (lam : ComplexCharacterParameter K (chamberParabolic K m d sl e))
    (g : AdelicGroupPoints K (groupScheme K m d sl)) : ℂ :=
  hK.intertwiningOperator hK' (chamberUnipotentHom K m d sl e) (chamberLeviHom he)
    (chamberUnipotentHom K m d sl e') (𝟙 _) (chamberLeviProjection he') 1 φ lam g

end Langlands.Global.EvenOrthogonalGroupScheme

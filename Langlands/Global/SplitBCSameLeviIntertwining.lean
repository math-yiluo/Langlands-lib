import Langlands.Global.SplitBCLeviProjection
import Langlands.Global.AdelicIntertwiningOperator
import Langlands.Global.AdelicWeylFamilyCounting

/-!
# Same-Levi global intertwining operators for split `Sp_{2n}` and `SO_{2n+1}`

In characteristic zero, for the cuts `c`, the standard Levi `M = standardLevi K b n c` of
`G = splitBC K b n` lies in the block parabolic subgroup scheme of every *chamber weight* `e`:
integer weights compatible with the Gram matrix whose level sets are those of the standard weights
`cutWeight b n c`. These parabolics are the parabolics `P ∈ 𝒫(M)` with Levi component `M`. For
each chamber weight this module gives the closed inclusions `M ⟶ P ⟶ G`, the unipotent radical
`U ⟶ P`, and the Levi projection `P ⟶ M` (a retraction of the inclusion), and it specializes the
Library's adelic integral to Weyl element `1` and the identity of `M` for comparison with
Arthur's §2.3. Over general fields the algebraic construction uses the corresponding
bilinear equations and intersections with GL block subgroups.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.GroupScheme _root_.Langlands.Endoscopy
open _root_.Langlands.GroupScheme.GeneralLinear
open _root_.Langlands.Global.AdelicGroupPoints

variable (K : Type u) [Field K] (b : SplitBC.Family) (n : ℕ)

/-- Weights `e` are *chamber weights* for the cuts `c`: they are compatible with the Gram matrix
of `splitBC K b n` and have the same level sets as the standard weights `cutWeight b n c`, so that
the block parabolic of `e` has the standard Levi of `c` as its block Levi. -/
def IsChamberWeight (c : EvenOrthogonal.Cuts n) (e : SplitBC.Index b n → ℤ) : Prop :=
  FormIsometry.IsFormWeight (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO) e ∧
    ∀ i j, e i = e j ↔ cutWeight b n c i = cutWeight b n c j

/-- The standard weights are chamber weights. -/
theorem isChamberWeight_cutWeight (c : EvenOrthogonal.Cuts n) :
    IsChamberWeight K b n c (cutWeight b n c) :=
  ⟨isFormWeight_cutWeight K b n c, fun _ _ => Iff.rfl⟩

/-- Intersection with the GL block parabolic of weights `e`. -/
abbrev chamberParabolic (e : SplitBC.Index b n → ℤ) : GroupScheme (Spec (CommRingCat.of K)) :=
  FormIsometry.parabolic (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO) e

/-- Its closed inclusion into `splitBC K b n`. -/
abbrev chamberParabolicHom (e : SplitBC.Index b n → ℤ) :
    chamberParabolic K b n e ⟶ splitBC K b n :=
  FormIsometry.parabolicHom _ _ _

/-- Intersection with the GL block unipotent subgroup. For chamber weights in
characteristic zero this gives the unipotent radical. -/
abbrev chamberUnipotent (e : SplitBC.Index b n → ℤ) : GroupScheme (Spec (CommRingCat.of K)) :=
  FormIsometry.unipotent (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO) e

/-- Its closed inclusion into the block parabolic. -/
abbrev chamberUnipotentHom (e : SplitBC.Index b n → ℤ) :
    chamberUnipotent K b n e ⟶ chamberParabolic K b n e :=
  FormIsometry.unipotentHom _ _ _

instance isAffine_chamberParabolic (e : SplitBC.Index b n → ℤ) :
    IsAffine (chamberParabolic K b n e).X.left := by
  change IsAffine (Spec _)
  infer_instance

instance isAffine_chamberUnipotent (e : SplitBC.Index b n → ℤ) :
    IsAffine (chamberUnipotent K b n e).X.left := by
  change IsAffine (Spec _)
  infer_instance

instance isClosedImmersion_chamberParabolicHom (e : SplitBC.Index b n → ℤ) :
    IsClosedImmersion (chamberParabolicHom K b n e).hom.hom.left :=
  Corepresented.isClosedImmersion_cutHom _

instance isClosedImmersion_chamberUnipotentHom (e : SplitBC.Index b n → ℤ) :
    IsClosedImmersion (chamberUnipotentHom K b n e).hom.hom.left :=
  Corepresented.isClosedImmersion_cutHom _

instance isClosedImmersion_chamberUnipotentHom_comp (e : SplitBC.Index b n → ℤ) :
    IsClosedImmersion (chamberUnipotentHom K b n e ≫ chamberParabolicHom K b n e).hom.hom.left :=
  inferInstanceAs (IsClosedImmersion ((chamberUnipotentHom K b n e).hom.hom.left ≫
    (chamberParabolicHom K b n e).hom.hom.left))

instance isAffine_splitBC : IsAffine (splitBC K b n).X.left :=
  FormIsometry.isAffine_groupScheme _ _

instance locallyOfFiniteType_splitBC : LocallyOfFiniteType (splitBC K b n).X.hom := by
  have : Smooth (GeneralLinear.groupScheme (SplitBC.Index b n) (CommRingCat.of K)).X.hom :=
    GeneralLinear.smoothStatement _ _
  have := Corepresented.isClosedImmersion_cutHom
    (FormIsometry.isCutOutBy (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO))
  rw [← Over.w (FormIsometry.inclusion (R := CommRingCat.of K) (SplitBC.gram b n K)
    (b = .oddSO)).hom.hom]
  infer_instance

variable {K b n}

/-- A homomorphism of group schemes is determined by its composite with a monomorphism. -/
private theorem ext_of_comp_mono {S : Scheme.{u}} {A B C : GroupScheme S} {f g : A ⟶ B}
    (m : B ⟶ C) [Mono m.hom.hom] (h : f ≫ m = g ≫ m) : f = g := by
  apply (Grp.forget (Over S)).map_injective
  apply (cancel_mono m.hom.hom).mp
  exact congrArg (fun f => f.hom.hom) h

/-- The block Levi subgroup functor of `GL_n` depends only on the level sets of the weights. -/
private theorem blockLevi_eq {e e' : SplitBC.Index b n → ℤ} (h : ∀ i j, e i = e j ↔ e' i = e' j) :
    blockLevi (SplitBC.Index b n) (CommRingCat.of K) e =
      blockLevi (SplitBC.Index b n) (CommRingCat.of K) e' := by
  ext T x
  rw [mem_blockLevi, mem_blockLevi]
  exact forall_congr' fun i => forall_congr' fun j => imp_congr_left (not_congr (h i j))

variable {c : EvenOrthogonal.Cuts n} {e : SplitBC.Index b n → ℤ}

/-- The standard Levi lies in the block parabolic of every chamber weight. -/
theorem range_standardLevi_le (he : IsChamberWeight K b n c e) :
    SubgroupFunctor.range (standardLeviHom K b n c ≫ standardParabolicHom K b n c) ≤
      SubgroupFunctor.range (chamberParabolicHom K b n e) := by
  change SubgroupFunctor.range (FormIsometry.leviHom _ _ _ ≫ FormIsometry.parabolicHom _ _ _) ≤
    SubgroupFunctor.range (FormIsometry.parabolicHom _ _ _)
  rw [FormIsometry.range_leviHom_comp_parabolicHom, FormIsometry.range_parabolicHom]
  intro T x hx
  rw [SubgroupFunctor.mem_comap, mem_blockParabolic]
  rw [SubgroupFunctor.mem_comap, mem_blockLevi] at hx
  exact fun i j hij => hx i j fun h => hij.ne ((he.2 i j).2 h)

/-- The closed inclusion of the standard Levi `M` into the block parabolic of a chamber
weight. -/
def chamberLeviHom (he : IsChamberWeight K b n c e) :
    standardLevi K b n c ⟶ chamberParabolic K b n e :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE
    (F := SubgroupFunctor.range (chamberParabolicHom K b n e)) (i := chamberParabolicHom K b n e) ⟨FormIsometry.mono_parabolicHom, rfl⟩ _
    (range_standardLevi_le he)

/-- The inclusion of `M` into the chamber parabolic followed by the inclusion into `G` is the
inclusion of `M` into `G`. -/
@[reassoc]
theorem chamberLeviHom_comp (he : IsChamberWeight K b n c e) :
    chamberLeviHom he ≫ chamberParabolicHom K b n e =
      standardLeviHom K b n c ≫ standardParabolicHom K b n c :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _

/-- For the standard weights, the inclusion is the standard Levi inclusion. -/
theorem chamberLeviHom_cutWeight :
    chamberLeviHom (isChamberWeight_cutWeight K b n c) = standardLeviHom K b n c :=
  ext_of_comp_mono (standardParabolicHom K b n c) (chamberLeviHom_comp _)

instance mono_chamberLeviHom (he : IsChamberWeight K b n c e) :
    Mono (chamberLeviHom he).hom.hom := by
  have h : (chamberLeviHom he).hom.hom ≫ (chamberParabolicHom K b n e).hom.hom =
      (standardLeviHom K b n c ≫ standardParabolicHom K b n c).hom.hom :=
    congrArg (fun f => f.hom.hom) (chamberLeviHom_comp he)
  have : Mono ((chamberLeviHom he).hom.hom ≫ (chamberParabolicHom K b n e).hom.hom) := by
    rw [h]
    exact FormIsometry.mono_leviHom_comp_parabolicHom
  exact mono_of_mono _ (chamberParabolicHom K b n e).hom.hom

/-- The block Levi of a chamber weight, as a subgroup scheme of `G`, is the standard Levi. -/
private theorem range_levi_eq (he : IsChamberWeight K b n c e) :
    SubgroupFunctor.range (FormIsometry.leviHom (R := CommRingCat.of K) (SplitBC.gram b n K)
        (b = .oddSO) e ≫ FormIsometry.parabolicHom _ _ _) =
      SubgroupFunctor.range (standardLeviHom K b n c ≫ standardParabolicHom K b n c) := by
  change _ = SubgroupFunctor.range (FormIsometry.leviHom _ _ _ ≫ FormIsometry.parabolicHom _ _ _)
  rw [FormIsometry.range_leviHom_comp_parabolicHom, FormIsometry.range_leviHom_comp_parabolicHom,
    blockLevi_eq he.2]

/-- The identification of the block Levi of a chamber weight with the standard Levi. -/
private def leviToStandard (he : IsChamberWeight K b n c e) :
    FormIsometry.levi (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO) e ⟶
      standardLevi K b n c :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE
    (F := SubgroupFunctor.range (standardLeviHom K b n c ≫ standardParabolicHom K b n c))
    (i := standardLeviHom K b n c ≫ standardParabolicHom K b n c)
    ⟨FormIsometry.mono_leviHom_comp_parabolicHom, rfl⟩ _ (range_levi_eq he).le

private theorem leviToStandard_comp (he : IsChamberWeight K b n c e) :
    leviToStandard he ≫ standardLeviHom K b n c ≫ standardParabolicHom K b n c =
      FormIsometry.leviHom _ _ _ ≫ FormIsometry.parabolicHom _ _ _ :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _

/-- The Levi projection of the block parabolic of a chamber weight onto the standard Levi `M`:
the block diagonal part of a matrix. -/
def chamberLeviProjection (he : IsChamberWeight K b n c e) :
    chamberParabolic K b n e ⟶ standardLevi K b n c :=
  FormIsometry.leviProjection he.1 ≫ leviToStandard he

/-- The Levi projection is a retraction of the inclusion of `M`. -/
theorem chamberLeviHom_comp_chamberLeviProjection (he : IsChamberWeight K b n c e) :
    chamberLeviHom he ≫ chamberLeviProjection he = 𝟙 _ := by
  -- `M` lies in the block Levi of `e`
  let k : standardLevi K b n c ⟶
      FormIsometry.levi (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO) e :=
    SubgroupFunctor.IsRepresentedBy.liftOfLE
      (F := SubgroupFunctor.range (FormIsometry.leviHom (R := CommRingCat.of K)
        (SplitBC.gram b n K) (b = .oddSO) e ≫ FormIsometry.parabolicHom _ _ _))
      (i := FormIsometry.leviHom (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO) e ≫
        FormIsometry.parabolicHom _ _ _)
      ⟨FormIsometry.mono_leviHom_comp_parabolicHom, rfl⟩ _ (range_levi_eq he).ge
  have hk : k ≫ FormIsometry.leviHom _ _ _ ≫ FormIsometry.parabolicHom _ _ _ =
      standardLeviHom K b n c ≫ standardParabolicHom K b n c :=
    SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _
  have hk' : k ≫ FormIsometry.leviHom _ _ _ = chamberLeviHom he :=
    ext_of_comp_mono (chamberParabolicHom K b n e)
      (by rw [Category.assoc, hk, chamberLeviHom_comp])
  have hks : k ≫ leviToStandard he = 𝟙 _ :=
    ext_of_comp_mono (standardLeviHom K b n c ≫ standardParabolicHom K b n c)
      (by rw [Category.assoc, leviToStandard_comp, hk, Category.id_comp])
  rw [← hk', chamberLeviProjection, Category.assoc, ← Category.assoc (FormIsometry.leviHom _ _ _),
    FormIsometry.leviHom_comp_leviProjection, Category.id_comp, hks]

/-- With the Weyl element `1` and the identity of `M`, the parabolics of two chamber weights
form a Weyl conjugation in the sense of the Library's adelic intertwining operators. -/
theorem isWeylConjugation_chamber {e' : SplitBC.Index b n → ℤ} (he : IsChamberWeight K b n c e)
    (he' : IsChamberWeight K b n c e') :
    IsWeylConjugation (chamberParabolicHom K b n e) (chamberLeviHom he)
      (chamberParabolicHom K b n e') (chamberLeviHom he')
      (1 : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (splitBC K b n).X) (𝟙 _) :=
  ⟨inferInstance, by
    rw [innerIso_one_inv, Category.id_comp, Category.comp_id, chamberLeviHom_comp,
      chamberLeviHom_comp]⟩

variable [NumberField K]

/-- **Same-Levi global intertwining operator.** For chamber weights `e` and `e'` of the cuts `c`
(parabolics `P` and `P'` of `G = splitBC K b n` with the common Levi `M = standardLevi K b n c`),
a compact subgroup `𝒦 ≤ G(𝔸_K)` with `P(𝔸)𝒦 = P'(𝔸)𝒦 = G(𝔸)` (`hK`, `hK'`), a function `φ` on `G(𝔸_K)`
and `λ ∈ X^*(P) ⊗ ℂ`, this is the value at `g` of the Library's adelic integral
`IsIwasawaCompact.intertwiningOperator` with Weyl element `1`, Levi isomorphism `𝟙 M`, the
unipotent radicals of `P` and `P'` and the Levi projection of `P'`, i.e.
`m_{P'}(g)^{-λ'} ∫_{(N_{P'}(K) ∩ N_P(𝔸)) \ N_{P'}(𝔸)} φ_λ(n g) dn`, where `λ'` is `λ` transported
to `X^*(P') ⊗ ℂ` through `M` and the Haar measure on `N_{P'}(𝔸)` gives `N_{P'}(K) \ N_{P'}(𝔸)`
volume `1`. It uses `Quotient.out` and is zero for nonintegrable inputs. Comparison with
Arthur's continued operator requires induced automorphic sections and compatible measures. -/
def sameLeviIntertwiningOperator {e' : SplitBC.Index b n → ℤ} (he : IsChamberWeight K b n c e)
    (he' : IsChamberWeight K b n c e') {𝒦 : Subgroup (AdelicGroupPoints K (splitBC K b n))}
    (hK : IsIwasawaCompact (chamberParabolicHom K b n e) 𝒦)
    (hK' : IsIwasawaCompact (chamberParabolicHom K b n e') 𝒦)
    (φ : AdelicGroupPoints K (splitBC K b n) → ℂ)
    (lam : ComplexCharacterParameter K (chamberParabolic K b n e))
    (g : AdelicGroupPoints K (splitBC K b n)) : ℂ :=
  hK.intertwiningOperator hK' (chamberUnipotentHom K b n e) (chamberLeviHom he)
    (chamberUnipotentHom K b n e') (𝟙 _) (chamberLeviProjection he') 1 φ lam g

end Langlands.Global.ClassicalMatrixModel

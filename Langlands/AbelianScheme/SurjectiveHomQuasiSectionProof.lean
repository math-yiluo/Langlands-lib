import Langlands.AbelianScheme.SurjectiveHomQuasiSectionStatement
import Langlands.AbelianScheme.SurjectiveHomQuasiSectionReduction
import Langlands.GroupScheme.FieldFiniteKernelHomIsogeny
import Langlands.AlgebraicGeometry.Picard.AmplePullbackTrivialFiniteImage
import Langlands.AlgebraicGeometry.Picard.MumfordPointClassAntidiagonal
import Langlands.AlgebraicGeometry.Picard.AmpleMumfordMapIsogeny
import Langlands.AlgebraicGeometry.Picard.AmpleTensorProof
import Langlands.AlgebraicGeometry.Picard.MumfordSchemeMapHomomorphismProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.QuasiSeparatedDualWitness
import Langlands.AbelianScheme.FieldAmpleExistenceProof
import Langlands.AbelianScheme.MultiplicationSpecialization
import Langlands.AbelianScheme.MultiplicationIsogenyProof
import Langlands.AlgebraicGeometry.Modules.PullbackTensorProof
import Langlands.AlgebraicGeometry.Modules.PullbackTensorCompatibilityProofs
import Langlands.AlgebraicGeometry.Modules.PullbackTensorUnitProofs
import Langlands.AlgebraicGeometry.Modules.ExplicitPullbackTensorAssociativityProofs
import Langlands.AlgebraicGeometry.Modules.TensorMonoidalComparisonProofs
import Langlands.AlgebraicGeometry.Picard.PicardZeroPullbackProof
import Langlands.AlgebraicGeometry.Picard.MumfordBundlePicardZeroProof
import Langlands.AlgebraicGeometry.Picard.PicardZeroUniversalBaseChangeProof

/-!
# Surjective homomorphisms of abelian varieties have quasi-sections

Let `f : A ⟶ B` be a surjective homomorphism of abelian varieties over a field. With Mumford
homomorphisms `λ_A`, `λ_B` of ample line bundles and the dual `f^∨ : B^∨ ⟶ A^∨`, the map
`φ = λ_B ≫ f^∨` has finite kernel. For a quasi-inverse `ψ` of the isogeny `λ_A`, the
endomorphism `(φ ≫ ψ) ≫ f` of `B` has finite kernel, and its quasi-inverse gives the section
up to multiplication by `n`. Both finiteness statements come from the same argument: an
ample bundle that becomes trivial on a proper scheme forces finite image.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

noncomputable section

namespace Langlands.AbelianScheme.SurjectiveHomQuasiSection

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AbelianScheme.Rosati Langlands.AbelianScheme.MumfordPicardClass

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The nine tensor and Picard inputs of the dual abelian scheme, from their proofs. -/
theorem prerequisites : Prerequisites.{u} :=
  ⟨pullbackTensorComparisonIsIso, pullbackTensorComposition, pullbackTensorUnitCoherence,
    explicitPullbackTensorAssociativity, tensorMonoidalLeftUnitorComparison,
    pullbackTensorSymmetry, picardZeroPullback, mumfordBundlePicardZero,
    picardZeroUniversalBaseChange⟩

variable {k : Type u} [Field k]

/-- Dual data of an abelian variety over a field: the Library's dual scheme, its geometry, and
the tensor inverse of the Poincaré bundle with its evaluation. -/
def dualData (A : AbelianScheme (Spec (.of k))) : DualData A :=
  let W := PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A
  ⟨W.hasDual, W.geometry, W.inverseBundle, W.evaluation⟩

/-- An ample line bundle `L` on `A` with the normalization data that define its Mumford map:
a bundle `B` on the base with `e^*L ⊗ B ≅ O`, and an inverse of the normalized bundle. -/
structure MumfordData (P : Prerequisites.{u}) {S : Scheme.{u}} (A : AbelianScheme S) where
  /-- The ample line bundle. -/
  L : LineBundle A.X.left
  /-- `L` is ample. -/
  isAmple : L.IsAmple
  /-- The line bundle on the base used to normalize `L` along the unit section. -/
  baseInverse : LineBundle S
  /-- The normalization isomorphism `e^*L ⊗ B ≅ O`. -/
  baseEvaluation : tensorObj ((Scheme.Modules.pullback (unitSection A)).obj L.obj)
    baseInverse.obj ≅ structureSheaf S
  /-- An inverse of the normalized bundle. -/
  inverse : LineBundle A.X.left
  /-- The evaluation isomorphism `N ⊗ M ≅ O_A` for the normalized bundle `N`. -/
  evaluation : tensorObj (LineBundle.normalize P.preservation A.X.hom (unitSection A)
    (unitSection_comp A) L baseInverse baseEvaluation).obj.carrier inverse.obj ≅
      structureSheaf A.X.left

namespace MumfordData

variable {P : Prerequisites.{u}} {S : Scheme.{u}} {A : AbelianScheme S}

/-- The Mumford map `a ↦ [t_a^*L ⊗ L⁻¹]` of the data, as a morphism to the dual scheme. -/
abbrev map (d : MumfordData P A) (W : DualData A) : A.X ⟶ (W.dual P).X :=
  mumfordSchemeMapOfLineBundle P.preservation A d.L d.baseInverse d.baseEvaluation d.inverse
    d.evaluation P.square W.hasDual

/-- The Mumford map of the data as a homomorphism of abelian schemes `A ⟶ A^∨`. -/
def hom [QuasiSeparatedSpace S] (d : MumfordData P A) (W : DualData A) : A ⟶ W.dual P :=
  mumfordHomOfLineBundle P.preservation A d.L d.baseInverse d.baseEvaluation d.inverse
    d.evaluation P.square W.hasDual P.composition P.unitCoherence P.associativity P.comparison
    P.symmetry P.stability
    (relativeMumfordSchemeMapHomomorphism P.preservation P.stability P.square _ A _ _
      d.evaluation W.hasDual) W.inversePoincare W.evaluation W.geometry

lemma groupHom_hom [QuasiSeparatedSpace S] (d : MumfordData P A) (W : DualData A) :
    (groupHom (d.hom W)).hom.hom = d.map W := rfl

end MumfordData

/-- Every abelian variety over a field carries Mumford data. -/
theorem nonempty_mumfordData (P : Prerequisites.{u}) (A : AbelianScheme (Spec (.of k))) :
    Nonempty (MumfordData P A) := by
  obtain ⟨L, hL⟩ := GroupScheme.fieldAmpleExistence k A.toGrp A.smooth A.proper
    A.geometricallyConnected
  let B := (LineBundle.pullback (unitSection A)).obj L
  let N := (RigidifiedLineBundle.forget _).obj
    (LineBundle.normalize P.preservation A.X.hom (unitSection A) (unitSection_comp A) L
      B.inverse B.tensorInverseIso)
  exact ⟨⟨L, hL, B.inverse, B.tensorInverseIso, N.inverse, N.tensorInverseIso⟩⟩

set_option maxHeartbeats 1600000 in
/-- Over any field, the Mumford homomorphism of an ample line bundle is an isogeny. -/
theorem MumfordData.isIsogeny (P : Prerequisites.{u}) {A : AbelianScheme (Spec (.of k))}
    (d : MumfordData P A) (W : DualData A) : GroupScheme.IsIsogeny (groupHom (d.hom W)) := by
  have hk := AmpleMumfordIsogeny.isFinite_kernel P k A W (d.hom W) d.L d.baseInverse
    d.baseEvaluation d.inverse d.evaluation d.isAmple rfl
  have hfin : IsFinite (groupHom (d.hom W)).hom.hom.left :=
    GroupScheme.HomIsogeny.isFinite_of_finite_kernel (groupHom (d.hom W))
  have hsurj : Surjective (groupHom (d.hom W)).hom.hom.left := by
    have hmap : (groupHom (d.hom W)).hom.hom.left =
        (mumfordSchemeMap P.preservation P.square A
          (LineBundle.normalize P.preservation A.X.hom (unitSection A)
            (unitSection_comp A) d.L d.baseInverse d.baseEvaluation) d.inverse d.evaluation
            W.hasDual).left := rfl
    rw [hmap] at hfin ⊢
    exact ⟨fieldFiniteMumfordMapSurjective P.preservation P.square k A W.hasDual _ d.inverse
      d.evaluation hfin⟩
  exact GroupScheme.HomIsogeny.isIsogeny_of_finite_kernel_of_surjective_of_field
    (groupHom (d.hom W)) inferInstance inferInstance inferInstance inferInstance hk hsurj

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- Let `x : T ⟶ A` be a point with `T` proper over the field. If the class of `x ≫ φ_L` becomes
trivial along the section `t ↦ (t, -x t)`, then `x` has finite image: the ample bundle
`L ⊗ (-1)^*L` pulls back to a trivial bundle along `x`. -/
theorem finite_range_of_pullback_negSection_eq_zero (P : Prerequisites.{u})
    {A : AbelianScheme (Spec (.of k))} (W : DualData A) (d : MumfordData P A)
    {T : Over (Spec (.of k))} [IsProper T.hom] (x : T ⟶ A.X)
    (h : Group.pullback (negSection A x) (pointClass P A W (x ≫ d.map W)) = 0) :
    (Set.range x.left).Finite := by
  rw [pullback_negSection_pointClass_mumford P k A W d.L d.baseInverse d.baseEvaluation
    d.inverse d.evaluation x, neg_eq_zero] at h
  let ιA : A.X.left ⟶ A.X.left := (TranslationStabilizer.inversion A).left
  have hinv : (x⁻¹).left = x.left ≫ ιA := by
    rw [Hom.inv_def, GrpObj.inv_eq_inv]
    rfl
  have : IsIso ιA := inferInstanceAs (IsIso (TranslationStabilizer.inversion A).left)
  let L' : LineBundle A.X.left := LineBundle.tensor P.preservation d.L
    ((LineBundle.pullback ιA).obj d.L)
  have hL' : L'.IsAmple := ampleTensor _ _ _ _ ⟨Iso.refl _⟩ d.isAmple
    (closedImmersionPullbackAmple _ _ ιA d.L inferInstance d.isAmple)
  have hL'cl : L'.classOf = d.L.classOf + ((LineBundle.pullback ιA).obj d.L).classOf :=
    LineBundle.classOf_tensor P.preservation _ _
  have hcl : ((LineBundle.pullback x.left).obj L').classOf =
      (LineBundle.trivial T.left).classOf := by
    rw [LineBundle.classOf_trivial, ← Group.pullback_lineBundle_classOf, hL'cl, map_add,
      ← Group.pullback_lineBundle_classOf ιA, group_pullback_pullback, ← hinv,
      Group.pullback_lineBundle_classOf, Group.pullback_lineBundle_classOf]
    exact h
  exact finite_range_of_ample_pullback_trivial T.hom x.left L' hL'
    ((LineBundle.classOf_eq_iff _ _).mp hcl).some


/-- A proper morphism whose source has finitely many points is finite. -/
lemma isFinite_of_finite_univ {X Y : Scheme.{u}} (p : X ⟶ Y) [IsProper p]
    (h : (Set.univ : Set X).Finite) : IsFinite p := by
  have : LocallyQuasiFinite p :=
    LocallyQuasiFinite.of_finite_preimage_singleton p fun _ ↦ h.subset (Set.subset_univ _)
  exact IsFinite.of_isProper_of_locallyQuasiFinite p

/-- A proper morphism is finite if its source maps injectively onto a finite set. -/
lemma isFinite_of_injective_of_finite_range {X Y Z : Scheme.{u}} (p : X ⟶ Y) [IsProper p]
    (c : X ⟶ Z) (hc : Function.Injective c) (hr : (Set.range c).Finite) : IsFinite p :=
  isFinite_of_finite_univ p (Set.Finite.of_finite_image (by rwa [Set.image_univ]) hc.injOn)

/-- The dual `B^∨ ⟶ A^∨` of a homomorphism `f : A ⟶ B`. -/
abbrev dualMap (P : Prerequisites.{u}) {S : Scheme.{u}} {A B : AbelianScheme S} (WA : DualData A)
    (WB : DualData B) (f : A ⟶ B) : WB.dual P ⟶ WA.dual P :=
  dualAbelianSchemeMapFromEvaluation WA.hasDual WA.geometry P.preservation WA.inversePoincare
    WA.evaluation P.stability P.composition P.unitCoherence P.associativity P.comparison
    P.symmetry WB.hasDual WB.geometry WB.inversePoincare WB.evaluation f

lemma groupHom_dualMap (P : Prerequisites.{u}) {S : Scheme.{u}} {A B : AbelianScheme S}
    (WA : DualData A) (WB : DualData B) (f : A ⟶ B) :
    (groupHom (dualMap P WA WB f)).hom.hom =
      dualSchemeMap homPicardZeroPullback f WA.hasDual WB.hasDual := rfl

/-- The scheme kernel of a homomorphism of abelian varieties over a field is proper. -/
instance isProper_kernel {A B : AbelianScheme (Spec (.of k))} (g : A ⟶ B) :
    IsProper (GroupScheme.kernel (groupHom g)).X.hom := by
  rw [← Over.w (GroupScheme.kernelι (groupHom g)).hom.hom]
  infer_instance

lemma kernelι_comp {S : Scheme.{u}} {A B : AbelianScheme S} (g : A ⟶ B) :
    (GroupScheme.kernelι (groupHom g)).hom.hom ≫ (groupHom g).hom.hom = 1 := by
  rw [(GroupScheme.kernel_isPullback _).w]
  rfl

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- For a surjective homomorphism `f : A ⟶ B`, the composite `B ⟶ B^∨ ⟶ A^∨` of a Mumford map
of an ample bundle on `B` with the dual of `f` has finite kernel. -/
theorem isFinite_kernel_dual_comp (P : Prerequisites.{u}) {A B : AbelianScheme (Spec (.of k))}
    (WA : DualData A) (WB : DualData B) (dB : MumfordData P B) (f : A ⟶ B)
    (hf : Surjective (hom f)) :
    IsFinite (GroupScheme.kernel (groupHom (dB.hom WB ≫ dualMap P WA WB f))).X.hom := by
  let φ := dB.hom WB ≫ dualMap P WA WB f
  let Y := GroupScheme.kernel (groupHom φ)
  let y : Y.X ⟶ B.X := (GroupScheme.kernelι (groupHom φ)).hom.hom
  have hy : y ≫ (groupHom φ).hom.hom = 1 := kernelι_comp φ
  have hφ : (groupHom φ).hom.hom =
      dB.map WB ≫ dualSchemeMap homPicardZeroPullback f WA.hasDual WB.hasDual := rfl
  have hfl : (groupHom f).hom.hom.left = hom f := rfl
  have : IsProper (hom f) := by
    have : IsProper (hom f ≫ B.X.hom) := by rw [← hfl, Over.w]; infer_instance
    exact IsProper.of_comp _ B.X.hom
  have : Surjective (hom f) := hf
  let q := pullback.snd (hom f) y.left
  let j := pullback.fst (hom f) y.left
  let T : Over (Spec (.of k)) := Over.mk (q ≫ Y.X.hom)
  have : IsProper T.hom := by change IsProper (q ≫ Y.X.hom); infer_instance
  let x : T ⟶ A.X := Over.homMk j (by
    change j ≫ A.X.hom = q ≫ Y.X.hom
    rw [← Over.w (groupHom f).hom.hom, hfl, ← Category.assoc, pullback.condition,
      Category.assoc, Over.w y])
  let x' : T ⟶ Y.X := Over.homMk q rfl
  have hxx : x ≫ (groupHom f).hom.hom = x' ≫ y := by
    ext
    exact pullback.condition
  have h1 : (((x ≫ (groupHom f).hom.hom) ≫ dB.map WB) ≫
      dualSchemeMap homPicardZeroPullback f WA.hasDual WB.hasDual : T ⟶ (WA.dual P).X) = 1 := by
    rw [Category.assoc, ← hφ, hxx, Category.assoc, hy, MonObj.comp_one]
  have h2 := congrArg (Group.pullback (negSection A x)) (congrArg (pointClass P A WA) h1)
  rw [pointClass_one, map_zero, pointClass_dualSchemeMap_hom, group_pullback_pullback,
    negSection_homFamilySpaceMap] at h2
  have hrange := finite_range_of_pullback_negSection_eq_zero P WB dB _ h2
  have hleft : (x ≫ (groupHom f).hom.hom).left = q ≫ y.left := by rw [hxx]; rfl
  have hsub : Set.range y.left ⊆ Set.range (x ≫ (groupHom f).hom.hom).left := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨v, rfl⟩ := q.surjective z
    exact ⟨v, by rw [hleft]; rfl⟩
  exact isFinite_of_injective_of_finite_range Y.X.hom y.left y.left.isClosedEmbedding.injective
    (hrange.subset hsub)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- Let `f : A ⟶ B` be surjective, `φ : B ⟶ A^∨` the composite of a Mumford map of `B` with the
dual of `f`, and `ψ : A^∨ ⟶ A` with `ψ ≫ λ_A = n • 𝟙` for a Mumford isogeny `λ_A` of `A`. Then
`(φ ≫ ψ) ≫ f` has finite kernel. -/
theorem isFinite_kernel_comp (P : Prerequisites.{u}) {A B : AbelianScheme (Spec (.of k))}
    (WA : DualData A) (WB : DualData B) (dA : MumfordData P A) (dB : MumfordData P B)
    (f : A ⟶ B) (hf : Surjective (hom f)) (ψ : WA.dual P ⟶ A) (n : ℕ) (hn : 0 < n)
    (hψ : ψ ≫ dA.hom WA = n • 𝟙 _) :
    IsFinite (GroupScheme.kernel
      (groupHom (((dB.hom WB ≫ dualMap P WA WB f) ≫ ψ) ≫ f))).X.hom := by
  let φ := dB.hom WB ≫ dualMap P WA WB f
  let g := φ ≫ ψ
  let Z := GroupScheme.kernel (groupHom (g ≫ f))
  let z : Z.X ⟶ B.X := (GroupScheme.kernelι (groupHom (g ≫ f))).hom.hom
  have hz : z ≫ (groupHom (g ≫ f)).hom.hom = 1 := kernelι_comp (g ≫ f)
  let c : Z.X ⟶ A.X := z ≫ (groupHom g).hom.hom
  have hc : c ≫ (groupHom f).hom.hom = 1 := by
    rw [Category.assoc]
    exact hz
  let m := groupHom (n • 𝟙 (WA.dual P))
  have hcm : (c ≫ dA.map WA : Z.X ⟶ (WA.dual P).X) = (z ≫ (groupHom φ).hom.hom) ≫ m.hom.hom := by
    have h : (groupHom ψ).hom.hom ≫ dA.map WA = m.hom.hom := by
      change _ = (groupHom (n • 𝟙 (WA.dual P))).hom.hom
      rw [← hψ]
      rfl
    rw [← h]
    rfl
  have hcn : (c ≫ dA.map WA : Z.X ⟶ (WA.dual P).X) = (z ≫ (groupHom φ).hom.hom) ^ n := by
    have hid : (groupHom (𝟙 (WA.dual P))).hom.hom = 𝟙 _ := rfl
    rw [hcm, hom_nsmul_eq_pow, MonObj.comp_pow, hid, Category.comp_id]
  have hφcl : pointClass P A WA (z ≫ (groupHom φ).hom.hom) =
      Group.pullback ((homFamilySpaceMap f).app Z.X) (pointClass P B WB (z ≫ dB.map WB)) := by
    rw [← pointClass_dualSchemeMap_hom]
    congr 1
  have hcl : Group.pullback (negSection A c) (pointClass P A WA (c ≫ dA.map WA)) = 0 := by
    rw [hcn, pointClass_pow, map_nsmul, hφcl, group_pullback_pullback,
      negSection_homFamilySpaceMap, hc, negSection_one]
    exact (congrArg (n • ·) (pointClass_relativeSection P WB _)).trans (smul_zero n)
  have hrc := finite_range_of_pullback_negSection_eq_zero P WA dA c hcl
  have hr1 : (Set.range (c ≫ dA.map WA).left).Finite := by
    refine (hrc.image (dA.map WA).left).subset ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨c.left v, ⟨v, rfl⟩, rfl⟩
  have hmiso : GroupScheme.IsIsogeny m := by
    have := isIsogeny_multiplication_of_statement GroupScheme.multiplicationIsogeny (WA.dual P)
      (n : ℤ) (by exact_mod_cast hn.ne')
    rwa [multiplication, natCast_zsmul] at this
  have : IsFinite m.hom.hom.left := hmiso.1
  have hr2 : (Set.range (z ≫ (groupHom φ).hom.hom).left).Finite := by
    refine (m.hom.hom.left.finite_preimage hr1).subset ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨v, by rw [hcm]; rfl⟩
  have : IsFinite (GroupScheme.kernel (groupHom φ)).X.hom :=
    isFinite_kernel_dual_comp P WA WB dB f hf
  have : IsFinite (groupHom φ).hom.hom.left :=
    GroupScheme.HomIsogeny.isFinite_of_finite_kernel (groupHom φ)
  have hr3 : (Set.range z.left).Finite := by
    refine ((groupHom φ).hom.hom.left.finite_preimage hr2).subset ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  exact isFinite_of_injective_of_finite_range Z.X.hom z.left z.left.isClosedEmbedding.injective hr3

end SurjectiveHomQuasiSection

/-- A surjective homomorphism `f : A ⟶ B` of abelian varieties over a field has a section up to
multiplication by a positive integer: `g ≫ f = n • 𝟙 B` for some `g : B ⟶ A` and `n > 0`. -/
theorem surjectiveHomQuasiSection : SurjectiveHomQuasiSectionStatement.{u} := by
  intro k _ A B f hf
  have P := SurjectiveHomQuasiSection.prerequisites.{u}
  obtain ⟨dA⟩ := SurjectiveHomQuasiSection.nonempty_mumfordData P A
  obtain ⟨dB⟩ := SurjectiveHomQuasiSection.nonempty_mumfordData P B
  let WA := SurjectiveHomQuasiSection.dualData A
  let WB := SurjectiveHomQuasiSection.dualData B
  obtain ⟨ψ, n, hn, hψ, -⟩ := exists_quasiInverse_of_isIsogeny (dA.hom WA) (dA.isIsogeny P WA)
  exact exists_comp_eq_nsmul_of_isFinite_kernel f _
    (SurjectiveHomQuasiSection.isFinite_kernel_comp P WA WB dA dB f hf ψ n hn hψ)

end Langlands.AbelianScheme

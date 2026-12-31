import Langlands.Endoscopy.LieGlobal.AdelicTransport
import Langlands.Endoscopy.LieGlobal.StableTransportProof
import Langlands.Endoscopy.LieGlobal.ToralRegularity
import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport

/-! # Restricting centralizer transport to norm-one points -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [NumberField k]
  {G T : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  {X Y : Additive (lieKernel G k)} {i j : T ⟶ G}

namespace AdelicTransport

local notation "P" => AdelicGroupPoints.map k T G
local notation "R" => fun f : T ⟶ G => T.affinePointsTarget f (CommAlgCat.of k k)
local notation "S" => adelicLieStabilizer

private theorem adelic_iff (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i)
    (x : normOneSubgroup k G) :
    x ∈ S X ↔ ∃ t : AdelicGroupPoints k T, P i t = x.val := by
  change x ∈ S X ↔ x.val ∈ (SubgroupFunctor.range i).carrier
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (Adeles k))))
  rw [hi.2, Lie.mem_elementCentralizer_adjoint_iff]
  rfl

omit [NumberField k] in
private theorem rational_iff (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i)
    (x : RationalGroupPoints k G) :
    x ∈ rationalLieStabilizer X ↔ ∃ t : RationalGroupPoints k T, (R) i t = x := by
  change x ∈ rationalLieStabilizer X ↔ x ∈ (SubgroupFunctor.range i).carrier
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))
  have hid (y : Additive (lieKernel G k)) :
      lieKernelMapLinear G (Algebra.ofId (CommRingCat.of k) k) y = y := by
    apply Additive.toMul.injective
    exact lieKernelMap_id G _
  rw [hi.2, Lie.mem_elementCentralizer_adjoint_iff, hid]
  rfl

private theorem embedding (ci : IsClosedSubgroup i) :
    Topology.IsEmbedding (P i) := by
  let : IsClosedImmersion i.hom.hom.left := ci
  let : IsAffineHom T.X.hom := ci.isAffineHom
  let : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  exact T.isEmbedding_affinePointsTarget G (CommAlgCat.of k (Adeles k)) i

private def lift (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i)
    (x : S X) : AdelicGroupPoints k T :=
  ((adelic_iff hi x.val).mp x.property).choose

private theorem lift_spec (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i)
    (x : S X) : P i (lift hi x) = x.val.val :=
  ((adelic_iff hi x.val).mp x.property).choose_spec

private theorem principal_iff (ci : IsClosedSubgroup i)
    (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i) (x : S X) :
    x.val ∈ principalLieStabilizer X ↔ lift hi x ∈ rationalSubgroup k T := by
  have hr (t : RationalGroupPoints k T) :
      rational k G ((R) i t) = P i (rational k T t) :=
    DFunLike.congr_fun (rational_naturality k T i) t
  constructor
  · rintro ⟨a, ha, hax⟩
    obtain ⟨t, rfl⟩ := (rational_iff hi a).mp ha
    refine ⟨t, (embedding ci).injective ?_⟩
    rw [← hr, lift_spec]
    exact congrArg Subtype.val hax
  · rintro ⟨t, ht⟩
    refine ⟨(R) i t, (rational_iff hi _).mpr ⟨t, rfl⟩, Subtype.ext ?_⟩
    rw [rationalNormOne_val, hr, ht, lift_spec]

omit [IsAffine G.X.left] in
private theorem norm_one (hχ : ∀ χ : AlgebraicCharacter k G, j ≫ χ = i ≫ χ)
    (t : AdelicGroupPoints k T) (ht : P i t ∈ normOneSubgroup k G) :
    P j t ∈ normOneSubgroup k G := by
  rw [mem_normOneSubgroup] at ht ⊢
  intro χ
  rw [← characterNorm_comp, hχ, characterNorm_comp]
  exact ht χ

private def send (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i)
    (hj : (Lie.elementCentralizer G Y.toMul).IsRepresentedBy j)
    (hχ : ∀ χ : AlgebraicCharacter k G, j ≫ χ = i ≫ χ) (x : S X) : S Y :=
  ⟨⟨P j (lift hi x), norm_one hχ _ (by rw [lift_spec]; exact x.val.property)⟩,
    (adelic_iff hj _).mpr ⟨lift hi x, rfl⟩⟩

private theorem lift_send (cj : IsClosedSubgroup j)
    (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i)
    (hj : (Lie.elementCentralizer G Y.toMul).IsRepresentedBy j)
    (hχ : ∀ χ : AlgebraicCharacter k G, j ≫ χ = i ≫ χ) (x : S X) :
    lift hj (send hi hj hχ x) = lift hi x :=
  (embedding cj).injective (lift_spec hj _)

private theorem continuous_send (ci : IsClosedSubgroup i)
    (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i)
    (hj : (Lie.elementCentralizer G Y.toMul).IsRepresentedBy j)
    (hχ : ∀ χ : AlgebraicCharacter k G, j ≫ χ = i ≫ χ) :
    Continuous (send hi hj hχ) := by
  have h : Continuous (lift hi) := by
    apply (embedding ci).continuous_iff.mpr
    exact (continuous_subtype_val.comp continuous_subtype_val).congr fun x =>
      (lift_spec hi x).symm
  exact (((P j).continuous.comp h).subtype_mk _).subtype_mk _

private def equiv (ci : IsClosedSubgroup i) (cj : IsClosedSubgroup j)
    (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i)
    (hj : (Lie.elementCentralizer G Y.toMul).IsRepresentedBy j)
    (hχ : ∀ χ : AlgebraicCharacter k G, j ≫ χ = i ≫ χ) : S X ≃ₜ* S Y where
  toFun := send hi hj hχ
  invFun := send hj hi (fun χ => (hχ χ).symm)
  left_inv x := by
    refine Subtype.ext (Subtype.ext ?_)
    change P i (lift hj (send hi hj hχ x)) = x.val.val
    rw [lift_send cj, lift_spec]
  right_inv y := by
    refine Subtype.ext (Subtype.ext ?_)
    change P j (lift hi (send hj hi (fun χ => (hχ χ).symm) y)) = y.val.val
    rw [lift_send ci, lift_spec]
  map_mul' x y := by
    have h : lift hi (x * y) = lift hi x * lift hi y := by
      apply (embedding ci).injective
      rw [map_mul, lift_spec, lift_spec, lift_spec]
      rfl
    refine Subtype.ext (Subtype.ext ?_)
    change P j (lift hi (x * y)) = P j (lift hi x) * P j (lift hi y)
    rw [h, map_mul]
  continuous_toFun := continuous_send ci hi hj hχ
  continuous_invFun := continuous_send cj hj hi _

end AdelicTransport

open AdelicTransport

set_option maxHeartbeats 1000000 in
theorem adelicTransport : AdelicTransportStatement.{u} := by
  intro k _ _ K _ _ _ G _ _ T U X Y i j ci cj hi hj h
  let : IsAffineHom T.toGrp.X.hom := ci.isAffineHom
  let : IsAffineHom U.toGrp.X.hom := cj.isAffineHom
  obtain ⟨⟨e, he, _⟩, hc⟩ := stableTransport K X Y i j hi hj h
  have cj' : IsClosedSubgroup (e.hom ≫ j) := IsClosedSubgroup.iso_comp e cj
  have hj' : (Lie.elementCentralizer G Y.toMul).IsRepresentedBy (e.hom ≫ j) :=
    ⟨cj'.mono_overHom, (SubgroupFunctor.range_iso_comp e j).trans hj.2⟩
  have hχ (χ : AlgebraicCharacter k G) : (e.hom ≫ j) ≫ χ = i ≫ χ := by
    rw [Category.assoc]
    exact hc e he (Gm _) χ
  refine ⟨e, he, equiv ci cj' hi hj' hχ, ?_, ?_⟩
  · intro x t ht
    have ht' : t = lift hi x := (embedding ci).injective (ht.trans (lift_spec hi x).symm)
    rw [ht']
    rfl
  · intro x
    rw [principal_iff ci hi, principal_iff cj' hj']
    exact iff_of_eq (congrArg (fun t => t ∈ rationalSubgroup k T.toGrp)
      (lift_send cj' hi hj' hχ x)).symm

/-- The induced isomorphism of pairs for any two regular elements in one
stable class, with the centralizer presentations suppressed. -/
theorem adelicTransport_of_regular [LocallyOfFiniteType G.X.hom]
    (K : Type u) [Field K] [Algebra k K] [IsGalois k K]
    (hX : Weighted.RationalLie.RegularTorus X) (hY : Weighted.RationalLie.RegularTorus Y)
    (h : Y ∈ LieKernel.stable G K X) :
    ∃ E : adelicLieStabilizer X ≃ₜ* adelicLieStabilizer Y,
      ∀ x : adelicLieStabilizer X,
        x.val ∈ principalLieStabilizer X ↔ (E x).val ∈ principalLieStabilizer Y := by
  obtain ⟨_, T, i, ci, hi⟩ := hX
  obtain ⟨_, U, j, cj, hj⟩ := hY
  obtain ⟨_, _, E, _, hE⟩ := adelicTransport K X Y i j ci.2.1 cj.2.1 hi hj h
  exact ⟨E, hE⟩

end Langlands.Endoscopy.LieGlobal

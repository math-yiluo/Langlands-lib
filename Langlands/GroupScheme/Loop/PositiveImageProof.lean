import Langlands.GroupScheme.Loop.PositiveImage
import Langlands.GroupScheme.Loop.PositiveInterpolationProof
import Langlands.GroupScheme.Loop.CosetComparisonProof
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Preirreducibility by interpolation of positive loops -/

noncomputable section

universe u v

open CategoryTheory Opposite _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.IndSchemePresentation

variable {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F)

local notation "A" => CommAlgCat.of (CommRingCat.of K) K
local notation "S" => algSpec (CommRingCat.of K)

private theorem open_family (B : CommAlgCat.{u} K) (z : F.obj B)
    (U : Set (F.obj A)) (hU : @IsOpen _ P.geometricTopology U) :
    ∃ W : Set ((S).obj (op B)).left, IsOpen W ∧ ∀ f : B ⟶ A,
      ((S).map f.op).left (IsLocalRing.closedPoint K) ∈ W ↔ F.map f z ∈ U := by
  obtain ⟨n, j, rfl⟩ := P.exhaustive B z
  unfold geometricTopology at hU
  obtain ⟨V, ho, hv⟩ := isOpen_iSup_iff.mp hU n
  refine ⟨j.left ⁻¹' V, ho.preimage j.left.continuous, fun f => ?_⟩
  rw [P.natural]
  exact Set.ext_iff.mp hv ((S).map f.op ≫ j)

/-- Two opens met by the geometric specializations of an integral affine family
of finite type have a common specialization in the family. -/
theorem family_inter [IsAlgClosed K] (B : CommAlgCat.{u} K) [Algebra.FiniteType K B]
    [IsDomain B] (z : F.obj B) {U V : Set (F.obj A)}
    (hU : @IsOpen _ P.geometricTopology U) (hV : @IsOpen _ P.geometricTopology V)
    (f g : B ⟶ A) (hf : F.map f z ∈ U) (hg : F.map g z ∈ V) :
    ∃ h : B ⟶ A, F.map h z ∈ U ∩ V := by
  obtain ⟨W, hw, ew⟩ := P.open_family B z U hU
  obtain ⟨Z, hz, ez⟩ := P.open_family B z V hV
  have ht : LocallyOfFiniteType ((S).obj (op B)).hom := by
    rw [algSpec_obj_hom]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : JacobsonSpace ((S).obj (op B)).left := LocallyOfFiniteType.jacobsonSpace ((S).obj (op B)).hom
  have : PreirreducibleSpace ((S).obj (op B)).left :=
    inferInstanceAs (PreirreducibleSpace (PrimeSpectrum B))
  obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter hw hz ⟨_, (ew f).mpr hf⟩ ⟨_, (ez g).mpr hg⟩)
    (hw.inter hz).isLocallyClosed
  change IsClosed {x} at hc
  have hbase : ((S).obj (op A)).hom = 𝟙 (Spec (CommRingCat.of K)) := by
    rw [algSpec_obj_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  let y : (S).obj (op A) ⟶ (S).obj (op B) := Over.homMk (pointOfClosedPoint ((S).obj (op B)).hom x hc) (by
    exact (pointOfClosedPoint_comp _ _ _).trans hbase.symm)
  let h : B ⟶ A := (algSpec.fullyFaithful.preimage y).unop
  have e : (S).map h.op = y := algSpec.fullyFaithful.map_preimage y
  refine ⟨h, (ew h).mp ?_, (ez h).mp ?_⟩
  · rw [e, show y.left (IsLocalRing.closedPoint K) = x from pointOfClosedPoint_apply _ _ _ _]
    exact hx.1
  · rw [e, show y.left (IsLocalRing.closedPoint K) = x from pointOfClosedPoint_apply _ _ _ _]
    exact hx.2

end Langlands.IndSchemePresentation

namespace Langlands.GroupScheme.Loop

variable {K : Type u} [Field K]
    {J N : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}

local notation "A₀" => CommAlgCat.of (CommRingCat.of K) K

private theorem trivial_iff [Smooth N.X.hom] (g : (loop N).obj A₀) :
    (Quotient.mk _ (ofLoop N g) : Grassmannian N A₀) = Quotient.mk _ (ofLoop N (A := A₀) 1) ↔
      ∃ x : (positive N).obj A₀, (inclusion N).app A₀ x = g := by
  rw [eq_comm, Quotient.eq]
  change (ofLoop N (A := A₀) 1).Rel (ofLoop N g) ↔ _
  rw [ofLoop_rel_iff, inv_one, one_mul]
  rfl

private theorem represent [IsAlgClosed K] [Smooth J.X.hom] [Smooth N.X.hom]
    [IsAffineHom J.X.hom] (i : J ⟶ N) (p : grassmannian J ⟶ grassmannian N)
    (hp : IsLoopMap i p) (z : Grassmannian J A₀)
    (hz : p.app A₀ z = Quotient.mk _ (ofLoop N (A := A₀) 1)) :
    ∃ (g : (loop J).obj A₀) (x : (positive N).obj A₀),
      Quotient.mk _ (ofLoop J g) = z ∧ (inclusion N).app A₀ x = targetLoop i g := by
  obtain ⟨c, hc⟩ := (fieldCosetComparison (k := CommRingCat.of K) J K (Or.inl inferInstance)).2 z
  induction c using Quotient.inductionOn with
  | _ g =>
    have he : Quotient.mk _ (ofLoop J g) = z := hc
    have ht : p.app A₀ (Quotient.mk _ (ofLoop J g)) = _ := (congrArg (p.app A₀) he).trans hz
    obtain ⟨x, hx⟩ := (trivial_iff (targetLoop i g)).mp ((hp A₀ g).symm.trans ht)
    exact ⟨g, x, he, hx⟩

private theorem specialize (i : J ⟶ N) {B : CommAlgCat.{u} K}
    (x : (positive N).obj B) (g : (loop J).obj B)
    (hg : g ≫ i.hom.hom = (inclusion N).app B x) (f : B ⟶ A₀) :
    (inclusion N).app A₀ ((positive N).map f x) = targetLoop i ((loop J).map f g) := by
  have e : (inclusion N).app A₀ ((positive N).map f x) =
      (loop N).map f ((inclusion N).app B x) :=
    ConcreteCategory.congr_hom ((inclusion N).naturality f) x
  refine e.trans ?_
  rw [← hg]
  exact DFunLike.congr_fun (J.affinePointsTarget_naturality i ((punctured (CommRingCat.of K)).map f)) g

/-- Positive loops admit integral interpolations. Their unique lifts on punctured
discs give families in the neutral fibre connecting any two of its points. -/
theorem positiveImage : PositiveImageStatement.{u} := by
  intro K _ _ J N _ _ _ _ i p P hi hp hc A U V hu hv
  rintro ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  obtain ⟨g, x, rfl, hx⟩ := represent i p hp a ha
  obtain ⟨h, y, rfl, hy⟩ := represent i p hp b hb
  obtain ⟨B, hB, hd, f, l, w, hf, hl⟩ := positiveInterpolation N hc x y
  obtain ⟨r, hr⟩ := (bijective_loops i hi B).surjective ((inclusion N).app B w)
  let z : Grassmannian J B := Quotient.mk _ (ofLoop J (A := B) r)
  have hs (q : B ⟶ A) : (grassmannian J).map q z =
      Quotient.mk _ (ofLoop J ((loop J).map q r)) := Quotient.sound (ofLoop_map_rel J q r)
  have he (q : B ⟶ A) (t : (loop J).obj A)
      (ht : (inclusion N).app A ((positive N).map q w) = targetLoop i t) :
      (grassmannian J).map q z = Quotient.mk _ (ofLoop J t) := by
    have eq : (loop J).map q r = t :=
      (bijective_loops i hi A).injective ((specialize i w r hr q).symm.trans ht)
    rw [hs, eq]
  obtain ⟨q, hq⟩ := P.family_inter B z hu hv f l
    (by rw [he f g (by rw [hf, hx])]; exact hau)
    (by rw [he l h (by rw [hl, hy])]; exact hbv)
  refine ⟨_, ?_, hq⟩
  change p.app A ((grassmannian J).map q z) = _
  rw [hs]
  exact (hp A _).trans ((trivial_iff _).mpr ⟨_, specialize i w r hr q⟩)

end Langlands.GroupScheme.Loop

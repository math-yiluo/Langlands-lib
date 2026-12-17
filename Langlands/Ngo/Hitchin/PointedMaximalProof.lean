import Langlands.Ngo.Hitchin.PointedMaximal
import Langlands.Ngo.Hitchin.PointedMaximalWallProof
import Langlands.Ngo.Hitchin.MaximalMonodromyProof
import Langlands.Ngo.Hitchin.PointedSmoothLocusProof
import Langlands.Ngo.Hitchin.MarkedSplitCameralProof
import Langlands.AlgebraicGeometry.AlgClosedConnectedProof
import Langlands.AlgebraicGeometry.SmoothConnectedRelativeDimensionProof
import Langlands.AlgebraicGeometry.SmoothFieldRelativeDimensionDescent
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import Langlands.Ngo.Hitchin.ToralWallProof
import Langlands.Ngo.Hitchin.PointedIrreducibleProof
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

/-!
# The greatest pointed stratum has the maximal pair

Ngô, Lemma 5.4.8. At a rational point of the pointed space whose characteristic lies
in the open of smooth cameral curves with connected split curve, the split curve is a
smooth proper connected curve over the base curve, its own normalization, and every
embedded reflection fixes the zeros of a wall section. The maximal monodromy theorem
then forces the labelled pair to be the Weyl kernel with the full stabilizer. The
greatest stratum is dense and open, so it contains such a point.
-/

noncomputable section

universe u v w z d

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.Topology
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Hitchin.PointedMaximalProof

/-- Two relative dimensions of a smooth nonempty scheme over a field agree. -/
theorem relDim_unique (k : Type u) [Field k] (Z : Over (Spec (CommRingCat.of k)))
    [Nonempty Z.left] (n m : ℕ) [SmoothOfRelativeDimension n Z.hom]
    [SmoothOfRelativeDimension m Z.hom] : n = m := by
  have : Smooth Z.hom := SmoothOfRelativeDimension.smooth n Z.hom
  obtain ⟨z⟩ := (inferInstance : Nonempty Z.left)
  obtain ⟨V, hV, hzV, d, hd⟩ := smooth_field_affine_neighborhood k Z z
  let : IsAffine (openOver k Z V).left := hV
  let := hd
  have hn : SmoothOfRelativeDimension n (openOver k Z V).hom := by
    change SmoothOfRelativeDimension n (V.ι ≫ Z.hom)
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + n) (V.ι ≫ Z.hom))
  have hm : SmoothOfRelativeDimension m (openOver k Z V).hom := by
    change SmoothOfRelativeDimension m (V.ι ≫ Z.hom)
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + m) (V.ι ≫ Z.hom))
  have h1 := standardSmooth_dimension_eq_of_etale_source k (𝟙 (openOver k Z V)) n d ⟨z, hzV⟩
  have h2 := standardSmooth_dimension_eq_of_etale_source k (𝟙 (openOver k Z V)) m d ⟨z, hzV⟩
  omega

/-- A smooth connected scheme over a field which is étale over a smooth curve on a nonempty
open has relative dimension one. -/
theorem smooth_relDim_one (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] (Y : Scheme.{u}) [ConnectedSpace Y] (q : Y ⟶ X.left)
    [Smooth (q ≫ X.hom)] (O : Y.Opens) [Nonempty O] [Etale (O.ι ≫ q)] :
    SmoothOfRelativeDimension 1 (q ≫ X.hom) := by
  obtain ⟨n, hn⟩ := smoothConnectedRelativeDimension Y _ (q ≫ X.hom) inferInstance inferInstance
  have h0 : SmoothOfRelativeDimension n (Over.mk (O.ι ≫ q ≫ X.hom)).hom := by
    change SmoothOfRelativeDimension n (O.ι ≫ q ≫ X.hom)
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + n) (O.ι ≫ (q ≫ X.hom)))
  have h1 : SmoothOfRelativeDimension 1 (Over.mk (O.ι ≫ q ≫ X.hom)).hom := by
    change SmoothOfRelativeDimension 1 (O.ι ≫ q ≫ X.hom)
    rw [← Category.assoc]
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + 1) ((O.ι ≫ q) ≫ X.hom))
  have : Nonempty (Over.mk (O.ι ≫ q ≫ X.hom)).left := by
    change Nonempty O
    infer_instance
  obtain rfl := relDim_unique k (Over.mk (O.ι ≫ q ≫ X.hom)) n 1
  exact hn

/-- The identity of a normal scheme is a curve normalization. -/
theorem normalization_id (Y : Scheme.{u}) [IsNormal Y] : IsCurveNormalization (𝟙 Y) := by
  refine ⟨inferInstance, inferInstance, ⊤, ?_, ?_, inferInstance⟩
  · simp
  · simp

/-- The constant mark of a rational point of the pointed space lies over the regular
open of the curve. -/
theorem mark_regular {B : Scheme.{u}} (X : Over B) {A : Over B} {T C : Over X.left}
    (rs : C.left.Opens) (a : Parameter X C A) (π : T ⟶ C) (x : Over.mk (𝟙 B) ⟶ X)
    (z : Over.mk (𝟙 B) ⟶ pointedSpace X rs a π x) (p : B) :
    mark X x p ∈ regularOpen X rs ((Over.pullback X.hom).map z ≫ pointedParameter X rs a π x) := by
  let m := fixedMark X x A
  let f := forgetLift X rs a π m
  let g : pointedSpace X rs a π x ⟶ A := Over.homMk f rfl
  have ha : (Over.pullback X.hom).map z ≫ pointedParameter X rs a π x =
      (Over.pullback X.hom).map (z ≫ g) ≫ a := by
    simp only [pointedParameter, Functor.map_comp, Category.assoc]
    rfl
  have hmark : mark X x ≫ ((Over.pullback X.hom).map z ≫ pointedParameter X rs a π x).left =
      z.left ≫ f ≫ mark X m ≫ a.left := by
    rw [ha, Over.comp_left, ← Category.assoc, PointedSmoothLocus.mark_map]
    rfl
  change (mark X x ≫ ((Over.pullback X.hom).map z ≫ pointedParameter X rs a π x).left) p ∈ rs
  rw [hmark]
  exact ((pointedBase X rs a π m).hom (z.left p)).property

attribute [local instance] finite_weylGroup

/-- Ngô, Lemma 5.4.8, from the toral wall sections and the irreducibility of the
pointed space. -/
theorem pointedMaximal_of (hW : ToralWallSectionStatement.{u, v, w, z})
    (hI : PointedIrreducibleStatement.{u}) :
    PointedMaximalStatement.{u, v, w, z, d} := by
  intro k _ _ X _ _ _ D hD Θ _ ρ R _ M _ I N _ Q f a _ B δ E W T hT C hC π _ _ _ rs _ hrs
    α hπ hα Γ _ _ φ P _ _ _ F s hF A e x r hr V hVne hV c U H S L hL
  have : IsNormal (Spec (CommRingCat.of k)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)
  have key : ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U,
      (classify X e ((Over.pullback X.hom).map z ≫ pointedParameter X rs c π x)).left
        (IsLocalRing.closedPoint k) ∈ V →
      L (S.label (z.left (IsLocalRing.closedPoint k))) = (H, ⊤) := by
    intro z hzV
    let b := (Over.pullback X.hom).map z ≫ pointedParameter X rs c π x
    obtain ⟨hsm, hconn⟩ := hV b hzV
    obtain ⟨-, -, -, hall⟩ := hL.geometric k (𝟙 _) z
    let Y := splitCameralCover X P π b
    have hYsm : Smooth (Y.hom ≫ (family X _).hom ≫ X.hom) := by
      have := hsm
      change Smooth (splitCameralFst X P π b ≫ (cameralCover X π b).hom ≫ (family X _).hom ≫ X.hom)
      infer_instance
    have : IsNormal Y.left := isNormal_of_smooth (Y.hom ≫ (family X _).hom ≫ X.hom)
    obtain ⟨⟨m, hm, -⟩, hσ⟩ := hall Y.left (𝟙 _) (normalization_id Y.left)
    obtain ⟨σ, hσν, hσL⟩ := hσ m hm
    let C' : Over (Spec (CommRingCat.of k)) := Over.mk (Y.hom ≫ (family X _).hom ≫ X.hom)
    let g : C' ⟶ X := Over.homMk (Y.hom ≫ (family X _).hom)
    have : Surjective Y.hom := MarkedSplitCameralProof.split_surjective X b π (P := P)
    have : IsFinite Y.hom := splitCameral_finite X P π b
    have : IsIso (family X (Over.mk (𝟙 (Spec (CommRingCat.of k))))).hom := by
      change IsIso (pullback.snd (𝟙 _) X.hom)
      infer_instance
    have : SmoothOfRelativeDimension 1 C'.hom := by
      have : Smooth ((Y.hom ≫ (family X _).hom) ≫ X.hom) := by
        simpa only [Category.assoc] using hYsm
      have : Nonempty (Y.hom ⁻¹ᵁ regularOpen X rs b) := by
        obtain ⟨q, hq⟩ := Y.hom.surjective (mark X x (IsLocalRing.closedPoint k))
        refine ⟨⟨q, ?_⟩⟩
        change Y.hom q ∈ regularOpen X rs b
        rw [hq]
        exact mark_regular X rs c π x z _
      have : Etale ((Y.hom ⁻¹ᵁ regularOpen X rs b).ι ≫ Y.hom ≫ (family X _).hom) := by
        have := MarkedSplitCameralProof.split_etale X rs b π (P := P)
        rw [← Category.assoc, ← morphismRestrict_ι]
        infer_instance
      have : ConnectedSpace Y.left := hconn
      have := smooth_relDim_one k X Y.left (Y.hom ≫ (family X _).hom)
        (Y.hom ⁻¹ᵁ regularOpen X rs b)
      change SmoothOfRelativeDimension 1 (Y.hom ≫ (family X _).hom ≫ X.hom)
      simpa only [Category.assoc] using this
    have : IsProper C'.hom := by
      change IsProper (Y.hom ≫ (family X _).hom ≫ X.hom)
      infer_instance
    have : ConnectedSpace C'.left := hconn
    have : GeometricallyConnected C'.hom := by
      have : Smooth C'.hom := hYsm
      exact algClosedConnected k C'.left C'.hom
    have : Surjective g.left := by
      change Surjective (Y.hom ≫ (family X _).hom)
      infer_instance
    let ρσ := underlyingAction σ
    have hmax := (maximalMonodromy k X D hD C' g).2 (SemidirectProduct Q.weylGroup Γ φ)
      ρσ H _ (PointedMaximalWallProof.closure_reflections Q Γ φ) ?_ (m (IsLocalRing.closedPoint k)) ?_
    · exact hσL.symm.trans hmax.1
    · rintro _ ⟨i, rfl⟩
      obtain ⟨σw, hσw⟩ := PointedMaximalWallProof.wall_fixed hW k X D Θ ρ R M I N Q f a B δ E W C π α hπ hα Γ φ P F s hF _ b i
      refine ⟨σw, fun y _ hy => ?_⟩
      have h2 := hσν (SemidirectProduct.inl (RootPairing.weylGroup.ofIdx Q i))
      simp only [Category.id_comp] at h2
      have h3 := (Category.comp_id _).symm.trans h2
      show y ≫ (σ (SemidirectProduct.inl (RootPairing.weylGroup.ofIdx Q i))).asIso.hom.left = y
      rw [h3]
      exact hσw y hy
    · have h1 := congrArg Prod.fst hσL
      dsimp only at h1
      rw [h1]
      exact hL.weyl _
  refine ⟨key, ?_⟩
  have : IrreducibleSpace U.left := by
    obtain ⟨-, hgi⟩ := hI k X D hD T C hT hC π inferInstance rs hrs A e x.left (Over.w x)
    have hgi' : GeometricallyIrreducible U.hom := hgi
    exact hgi'.irreducibleSpace_of_subsingleton
  obtain ⟨i, hi, hopen, hdense⟩ := S.exists_generic
  obtain ⟨z0, hz0U, -, hz0V, -⟩ := pointedSmoothLocus k X D hD T C hC π rs hrs A e x V hVne
    (fun b hb => (hV b hb).1) ⟨_, hopen⟩ hdense
  refine ⟨i, hi, ?_⟩
  have h0 := key z0 hz0V
  rwa [show S.label (z0.left (IsLocalRing.closedPoint k)) = i from hz0U] at h0

end Langlands.Ngo.Hitchin.PointedMaximalProof

namespace Langlands.Ngo.Hitchin

/-- Ngô, Lemma 5.4.8: for degree greater than twice the genus, the label of the greatest
pointed stratum is the Weyl kernel with the full stabilizer. It combines the toral wall
section and the geometric irreducibility of the pointed fibres. -/
theorem pointedMaximal : PointedMaximalStatement.{u, v, w, z, d} :=
  PointedMaximalProof.pointedMaximal_of toralWallSection pointedIrreducible

end Langlands.Ngo.Hitchin

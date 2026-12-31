import Langlands.Stabilization.Descent.DescentOuter
import Langlands.Stabilization.Conventions.ArchOrbitalProof
import Langlands.GroupScheme.Reductive.PinnedScalarTransport
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.ProductFactorInclusion
import Langlands.GroupScheme.AffineWeilEmbeddingProduct

/-! # Inner twists cannot act by a particular folding -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients Endoscopy.SimultaneousTransfer

universe u

namespace DescentOuter

private theorem project {S : Scheme} {G H : GroupScheme S} (q : G ⟶ H)
    (j : H ⟶ G) (hj : j ≫ q = 𝟙 H) (f : G ≅ G) (g : H ≅ H)
    (h : f.hom ≫ q = q ≫ g.hom)
    (x : Over.mk (𝟙 S) ⟶ G.X) (hx : f = G.innerIso x) :
    g = H.innerIso (x ≫ q.hom.hom) := by
  rw [hx, innerIso_hom_comp] at h
  apply Iso.ext
  simpa only [← Category.assoc, hj, Category.id_comp] using
    congrArg (fun k => j ≫ k) h.symm

private theorem pinned {K : Type} [Field K] {D : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom D.X.hom] (p : SplitPinning D) (θ : p.Iso p)
    (hi : IsFppfLocallyInner θ.groupIso) : θ.indexEquiv = 1 := by
  have ht := Conventions.ArchOrbital.pinned_torus p θ hi
  apply Equiv.ext
  intro i
  apply p.rootDatum.root.injective
  have h := θ.root_eq i
  rw [ht] at h
  change 𝟙 p.torus ≫ p.rootDatum.root i = _ at h
  rw [Category.id_comp] at h
  exact h.symm

set_option maxHeartbeats 800000 in
private theorem restricted (F E : Type) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (H : GroupScheme (Spec (CommRingCat.of E))) [IsAffineHom H.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    (p : SplitPinning H) (θ : p.Iso p)
    (h : GeometricallyInner (AffineWeil.mapIso F E θ.groupIso)) : θ.indexEquiv = 1 := by
  let K := AlgebraicClosure F
  let emb : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := emb.toRingHom.toAlgebra
  let : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun x => (emb.commutes x).symm
  let : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K := F) E
  let b := algebraBaseMap F K
  let c := algebraBaseMap E K
  let A := fun τ : E →ₐ[F] K =>
    (GroupScheme.baseChange (Spec.map (CommRingCat.ofHom τ.toRingHom))).obj H
  let hs : ∀ x : E, ((minpoly F x).map (algebraMap F K)).Splits :=
    fun _ => IsAlgClosed.splits _
  let e := AffineWeil.embeddingProductIso F E K hs H
  let q := e.hom ≫ Limits.Pi.π A emb
  let j := piSingle A emb ≫ e.inv
  have hj : j ≫ q = 𝟙 (A emb) := by
    dsimp only [j, q]
    rw [Category.assoc, e.inv_hom_id_assoc, piSingle_π_self]
  let f := (GroupScheme.baseChange b).mapIso (AffineWeil.mapIso F E θ.groupIso)
  have hq : f.hom ≫ q = q ≫ ((GroupScheme.baseChange c).mapIso θ.groupIso).hom := by
    change (GroupScheme.baseChange b).map (AffineWeil.map F E θ.groupIso.hom) ≫
      e.hom ≫ Limits.Pi.π A emb = _
    rw [← Category.assoc, AffineWeil.embeddingProductIso_naturality, Category.assoc,
      AffineWeil.embeddingProductMap_π]
    exact (Category.assoc _ _ _).symm
  obtain ⟨x, hx⟩ := h
  have hg := project q j hj f _ hq x hx
  let : IsAffineHom ((GroupScheme.baseChange c).obj H).X.hom := by
    change IsAffineHom (Limits.pullback.snd H.X.hom c)
    infer_instance
  apply pinned _ (θ.baseChange (K := K))
  rw [SplitPinning.Iso.baseChange_groupIso, hg]
  exact isFppfLocallyInner_innerIso _ _

private theorem corrected {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    {f : G ≅ G} {g : H ≅ H} (a : rationalPoints G) (e : G ≅ H)
    (he : (f ≪≫ G.innerIso a) ≪≫ e = e ≪≫ g)
    (h : GeometricallyInner f) : GeometricallyInner g := by
  let b := toAlgebraicClosure F
  let C := GroupScheme.baseChange b
  obtain ⟨x, hx⟩ := h
  let y := baseChangeBasePoint b G a * x
  have hf : C.mapIso (f ≪≫ G.innerIso a) = (C.obj G).innerIso y := by
    apply Iso.ext
    rw [Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom]
    change (C.mapIso f).hom ≫ _ = _
    rw [hx, show y = baseChangeBasePoint b G a * x from rfl, innerIso_mul_hom]
  let d := C.mapIso e
  have hq : (C.mapIso (f ≪≫ G.innerIso a)).hom ≫ d.hom = d.hom ≫ (C.mapIso g).hom := by
    have hh := congrArg Iso.hom he
    simp only [Iso.trans_hom] at hh
    exact (C.map_comp _ _).symm.trans ((congrArg C.map hh).trans (C.map_comp _ _))
  exact ⟨_, project d.hom d.inv d.inv_hom_id _ _ hq y hf⟩

private theorem excluded {F : Type} [Field F] [NumberField F] (X : Triplet F)
    (hi : GeometricallyInner X.twist) : ¬ X.Particular := by
  rintro ⟨_, E, f, alg, fin, H, af, ax, lt, sc, p, θ, e, a, hd, he⟩
  have h := restricted F E H p θ (corrected a e he hi)
  rcases hd with ⟨h2, _⟩ | ⟨h3, _⟩
  · simp [h] at h2
  · simp [h] at h3

end DescentOuter

theorem descentOuter : DescentOuterStatement.{u} := by
  refine ⟨DescentOuter.restricted, DescentOuter.excluded, ?_⟩
  intro F _ _ V S
  have h : System.Parameters.InnerExclusion (S := S) :=
    fun i => DescentOuter.excluded _ i.property.2.1
  exact ⟨h, fun _ i => Set.eq_empty_of_forall_notMem fun _ hx => h i hx.1⟩

end Langlands.Stabilization.Descent

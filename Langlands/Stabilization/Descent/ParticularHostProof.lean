import Langlands.Stabilization.Descent.ParticularHost
import Langlands.GroupScheme.AffineWeilEmbeddingProduct
import Langlands.GroupScheme.ProductFactorInclusion
import Langlands.GroupScheme.Derived.FieldBaseChangeAssembly
import Langlands.GroupScheme.Derived.Functoriality
import Langlands.GroupScheme.Derived.SemisimplePerfectProof
import Langlands.GroupScheme.Lie.SmoothIsogenyDimension
import Langlands.GroupScheme.Rational.SubgroupProductGeometry

/-! # Particular triplets and positivity of the derived cover dimension -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent.DescentGeometry

open GroupScheme GeometricCoefficients

variable {F : Type} [Field F] [NumberField F] {X : Triplet F}

private theorem particular_iff_host (X : Triplet F) : X.Particular ↔ Nonempty (Host X) := by
  constructor
  · rintro ⟨ht, E, field, alg, fin, H, af, ax, lt, sc, p, θ, e, a, hd, he⟩
    exact ⟨@Host.mk F _ _ X ht E field alg fin H af ax lt sc p θ e a hd he⟩
  · rintro ⟨h⟩
    exact ⟨h.trivial, h.E, h.field, h.algebra, h.finite, h.H, h.affineHom, h.affine,
      h.finiteType, h.sc, h.pin, h.θ, h.e, h.a, h.diagram, h.twist⟩

/-- Each of the four diagrams supplies a simple root and hence a nonzero tangent vector. -/
private theorem factor_pos (h : Host X) : 0 < Lie.dimension h.H := by
  have hs : Nonempty ↥h.pin.base.support := by
    rcases h.diagram with ⟨_, hD | hA | hE⟩ | ⟨_, hT⟩
    · obtain ⟨n, _, e, _⟩ := hD
      exact ⟨e.symm 0⟩
    · obtain ⟨n, hn, e, _⟩ := hA
      exact ⟨e.symm ⟨0, by omega⟩⟩
    · obtain ⟨e, _⟩ := hE
      exact ⟨e.symm 0⟩
    · obtain ⟨e, _⟩ := hT
      exact ⟨e.symm 0⟩
  obtain ⟨a⟩ := hs
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨h.pin.pinning.rootVector a, h.pin.pinning.rootVector_ne_zero a⟩

/-- A perfect retract of a group is also a retract of its derived subgroup. -/
private theorem factor_le_derived {K : Type} [Field K]
    {H G D : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom H.X.hom] [IsAffineHom D.X.hom] [Smooth D.X.hom]
    (hp : IsDerivedSubgroup (𝟙 H)) {d : D ⟶ G} (hd : IsDerivedSubgroup d)
    (j : H ⟶ G) (q : G ⟶ H) (hj : j ≫ q = 𝟙 H) :
    Lie.dimension H ≤ Lie.dimension D := by
  have hr : hp.map hd j ≫ (d ≫ q) = 𝟙 H := by
    rw [← Category.assoc, hp.map_comp hd, Category.id_comp, hj]
  have hr' : (hp.map hd j).hom.hom ≫ (d ≫ q).hom.hom = 𝟙 H.X :=
    congrArg (fun f => f.hom.hom) hr
  have : Mono (hp.map hd j).hom.hom := mono_of_mono_fac hr'
  exact LinearMap.finrank_le_finrank_of_injective (Lie.targetMapLinear_injective (hp.map hd j) K)

omit [NumberField F] in
/-- Project to a single geometric factor of the restriction of scalars. -/
private theorem restricted_le_derived (E : Type) [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (H : GroupScheme (Spec (CommRingCat.of E))) [IsAffineHom H.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] (hH : IsSemisimple H)
    {G D : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [IsAffineHom D.X.hom] [Smooth D.X.hom] [ConnectedSpace D.X.left]
    (e : G ≅ AffineWeil.groupScheme F E H) {d : D ⟶ G} (hd : IsDerivedSubgroup d) :
    Lie.dimension H ≤ Lie.dimension D := by
  let K := AlgebraicClosure F
  let emb : E →ₐ[F] K := IsAlgClosed.lift
  let b := algebraBaseMap F K
  let c := Spec.map (CommRingCat.ofHom emb.toRingHom)
  let B := GroupScheme.baseChange b
  let A := fun τ : E →ₐ[F] K =>
    (GroupScheme.baseChange (Spec.map (CommRingCat.ofHom τ.toRingHom))).obj H
  have hs : ∀ x : E, ((minpoly F x).map (algebraMap F K)).Splits :=
    fun _ => IsAlgClosed.splits _
  let u := B.mapIso e ≪≫ AffineWeil.embeddingProductIso F E K hs H
  let j := piSingle A emb ≫ u.inv
  let q := u.hom ≫ Limits.Pi.π A emb
  have hj : j ≫ q = 𝟙 (A emb) := by
    dsimp only [j, q]
    rw [Category.assoc, u.inv_hom_id_assoc, piSingle_π_self]
  have hp : IsDerivedSubgroup (𝟙 H) :=
    ⟨(derivedSubgroup_total_admissible H).1,
      (SubgroupFunctor.range_id H).trans (semisimplePerfect E H hH).symm⟩
  have hpK : IsDerivedSubgroup (𝟙 (A emb)) := by
    have h := hp.baseChange_of_eq c (derivedSubgroup_baseChange_eq_of_field c H)
    rw [(GroupScheme.baseChange c).map_id] at h
    exact h
  have hdK : IsDerivedSubgroup (B.map d) :=
    hd.baseChange_of_eq b (derivedSubgroup_baseChange_eq_of_field b G)
  have := hH.isConnectedReductive.smooth
  have := hH.isConnectedReductive.connectedSpace
  have : IsAffineHom (A emb).X.hom := by
    change IsAffineHom (Limits.pullback.snd H.X.hom c)
    infer_instance
  have : IsAffineHom (B.obj D).X.hom := by
    change IsAffineHom (Limits.pullback.snd D.X.hom b)
    infer_instance
  have : Smooth (B.obj D).X.hom := by
    change Smooth (Limits.pullback.snd D.X.hom b)
    infer_instance
  calc
    Lie.dimension H = Lie.dimension (A emb) :=
      (SubgroupProductOrbit.lie_dimension_baseChange H c).symm
    _ ≤ Lie.dimension (B.obj D) := factor_le_derived hpK hdK j q hj
    _ = Lie.dimension D := SubgroupProductOrbit.lie_dimension_baseChange D b

private theorem host_pos (h : Host X) : 0 < X.dimSC := by
  have := X.group.reductive.isAffineHom
  have hr := X.group.cover.isSemisimple.isConnectedReductive
  have := hr.isAffineHom
  have := hr.smooth
  have := hr.connectedSpace
  have hc := X.group.cover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hc.isAffineHom
  have := hc.smooth
  have he : X.dimSC = Lie.dimension X.group.der :=
    Lie.finrank_kernel_eq_of_isogeny X.group.π X.group.cover.isCentralIsogeny.isIsogeny
  rw [he]
  exact (factor_pos h).trans_le
    (restricted_le_derived h.E h.H h.sc.isSemisimple h.e X.group.derived)

/-- The particular witnesses give a host and force positive dimension of the
supplied simply connected cover of the derived group. -/
theorem particularHost : ParticularHostStatement := by
  intro F _ _ X
  refine ⟨particular_iff_host X, fun hx => ?_⟩
  obtain ⟨h⟩ := (particular_iff_host X).mp hx
  exact host_pos h

end Langlands.Stabilization.Descent.DescentGeometry

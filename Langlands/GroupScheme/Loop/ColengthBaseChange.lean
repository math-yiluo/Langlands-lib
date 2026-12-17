import Langlands.GroupScheme.Loop.PicardKernel
import Langlands.GroupScheme.Loop.PowerSeriesFlat
import Langlands.GroupScheme.Lie.LocalSpecialization
import Mathlib.RingTheory.LocalRing.Length

/-! # Lie colength under extension of the coefficient field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.Loop

set_option backward.isDefEq.respectTransparency false in
private local instance affinePullback {S T : Scheme.{u}} (i : T ⟶ S)
    (G : GroupScheme S) [IsAffineHom G.X.hom] :
    IsAffineHom ((baseChange i).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom i)
  exact MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private theorem coker_length {R S M N U V : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup U] [Module S U] [AddCommGroup V] [Module S V]
    (f : M →ₗ[R] N) (g : U →ₗ[S] V)
    (e : U ≃ₗ[S] S ⊗[R] M) (d : V ≃ₗ[S] S ⊗[R] N)
    (h : ∀ x, d (g x) = f.baseChange S (e x)) :
    Module.length S (V ⧸ LinearMap.range g) =
      Module.length S (S ⊗[R] (N ⧸ LinearMap.range f)) := by
  let q := (LinearMap.range f).mkQ.baseChange S
  have hx : Function.Exact (f.baseChange S) q :=
    Module.Flat.lTensor_exact S (LinearMap.exact_map_mkQ_range f)
  have hs : Function.Surjective q :=
    LinearMap.lTensor_surjective S (LinearMap.range f).mkQ_surjective
  have hy : Function.Exact g (q.comp d.toLinearMap) := by
    intro y
    change q (d y) = 0 ↔ ∃ x, g x = y
    rw [hx]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨e.symm z, d.injective (by rw [h, e.apply_symm_apply, hz])⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, (h x).symm⟩
  exact (hy.linearEquivOfSurjective (hs.comp d.surjective)).length_eq

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The closed fibre length is the multiplicity in flat local base change
of the colength of the Lie map. -/
theorem lieColength_baseChange {R : Type u} [CommRing R] [IsLocalRing R]
    (S : Type u) [CommRing S] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Module.Flat R S]
    {G H : GroupScheme (Spec (CommRingCat.of R))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [Smooth G.X.hom] [Smooth H.X.hom]
    (f : G ⟶ H) :
    lieColength ((baseChange (Spec.algebraMap R S)).map f) =
      lieColength f * Module.length S (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) := by
  unfold lieColength
  rw [← IsLocalRing.length_baseChange]
  refine coker_length (Lie.targetMapLinear f R) _
    ((Lie.kernelBaseChangeLinearEquiv R S G S).trans (Lie.smoothKernelScalarExtension G S).symm)
    ((Lie.kernelBaseChangeLinearEquiv R S H S).trans (Lie.smoothKernelScalarExtension H S).symm) ?_
  intro x
  apply (Lie.smoothKernelScalarExtension H S).injective
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [← Lie.targetMapLinear_smoothKernelScalarExtension f S, LinearEquiv.apply_symm_apply]
  exact Lie.kernelBaseChangeLinearEquiv_target R S S f x

set_option backward.isDefEq.respectTransparency false in
/-- Extending the coefficients of a power series disc preserves Lie colength. -/
theorem lieColength_disc {K : Type u} [Field K] (L : Type u) [Field L] [Algebra K L]
    {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [Smooth G.X.hom] [Smooth H.X.hom]
    (f : G ⟶ H) :
    lieColength ((baseChange (Spec.map (CommRingCat.ofHom
      (PowerSeries.map (algebraMap K L))))).map f) = lieColength f := by
  let : Algebra (PowerSeries K) (PowerSeries L) := (PowerSeries.map (algebraMap K L)).toAlgebra
  have : IsLocalHom (algebraMap (PowerSeries K) (PowerSeries L)) :=
    inferInstanceAs (IsLocalHom (PowerSeries.map (algebraMap K L)))
  have : Module.Flat (PowerSeries K) (PowerSeries L) :=
    (faithfullyFlat_powerSeries_map (algebraMap K L)
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).flat
  have hm : (IsLocalRing.maximalIdeal (PowerSeries K)).map
      (algebraMap (PowerSeries K) (PowerSeries L)) = IsLocalRing.maximalIdeal (PowerSeries L) := by
    rw [PowerSeries.maximalIdeal_eq_span_X, PowerSeries.maximalIdeal_eq_span_X,
      Ideal.map_span, Set.image_singleton]
    change Ideal.span {PowerSeries.map (algebraMap K L) PowerSeries.X} = _
    rw [PowerSeries.map_X]
  refine (lieColength_baseChange (PowerSeries L) f).trans ?_
  have hs : IsSimpleModule (PowerSeries L) (PowerSeries L ⧸ IsLocalRing.maximalIdeal (PowerSeries L)) :=
    isSimpleModule_iff_quot_maximal.mpr
      ⟨IsLocalRing.maximalIdeal _, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩
  rw [hm, Module.length_eq_one_iff.mpr hs, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- Colength is invariant under a commuting square with invertible vertical maps. -/
theorem lieColength_iso {R : CommRingCat.{u}} {G H G' H' : GroupScheme (Spec R)}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H'.X.hom]
    {f : G ⟶ H} {g : G' ⟶ H'} (i : G ≅ G') (j : H ≅ H')
    (h : f ≫ j.hom = i.hom ≫ g) : lieColength f = lieColength g := by
  have : IsIso j.hom.hom.hom.left := (Over.forget _).map_isIso j.hom.hom.hom
  have : IsIso i.hom.hom.hom.left := (Over.forget _).map_isIso i.hom.hom.hom
  have hj : Function.Bijective (Lie.targetMapLinear j.hom R) :=
    ⟨Lie.targetMapLinear_injective _ _, Lie.targetMapLinear_surjective_of_smooth _ _ inferInstance⟩
  have hi := Lie.targetMapLinear_surjective_of_smooth i.hom R (by infer_instance)
  have hc (x : Additive (lieKernel G R)) :
      Lie.targetMapLinear j.hom R (Lie.targetMapLinear f R x) =
      Lie.targetMapLinear g R (Lie.targetMapLinear i.hom R x) := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change (x.toMul.val ≫ f.hom.hom) ≫ j.hom.hom.hom =
      (x.toMul.val ≫ i.hom.hom.hom) ≫ g.hom.hom
    rw [Category.assoc, Category.assoc]
    exact congrArg (fun a : G ⟶ H' => x.toMul.val ≫ a.hom.hom) h
  unfold lieColength
  refine (Submodule.Quotient.equiv _ _ (LinearEquiv.ofBijective _ hj) ?_).length_eq
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (hc x).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := hi z
    exact ⟨_, ⟨x, rfl⟩, hc x⟩

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    {G' H' : GroupScheme (Spec (CommRingCat.of (PowerSeries L)))}

local notation "b" => baseChange (Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K L))))

/-- Identification of a map on a larger disc with the pullback of a given map. -/
structure DiscMapExtension (f : G ⟶ H) (g : G' ⟶ H') where
  source : (b).obj G ≅ G'
  target : (b).obj H ≅ H'
  comm : (b).map f ≫ target.hom = source.hom ≫ g

/-- A calculation of Lie colength after a coefficient extension applies to
the original map, including when the models are identified by isomorphisms. -/
theorem DiscMapExtension.lieColength_eq
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [Smooth G.X.hom] [Smooth H.X.hom]
    [IsAffineHom G'.X.hom] [IsAffineHom H'.X.hom]
    {f : G ⟶ H} {g : G' ⟶ H'} (d : DiscMapExtension f g) :
    lieColength f = lieColength g :=
  (lieColength_disc L f).symm.trans (lieColength_iso d.source d.target d.comm)

end Langlands.GroupScheme.Loop

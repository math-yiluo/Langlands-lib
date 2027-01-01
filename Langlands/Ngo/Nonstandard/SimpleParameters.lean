import Langlands.Ngo.Nonstandard.DiscriminantOpen
import Langlands.Ngo.Nonstandard.SimpleFiber
import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-! # Constructibility of simple discriminant away from the marked support -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open AlgebraicGeometry CategoryTheory TensorProduct Topology
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Nonstandard
open Hitchin Hitchin.JetFlat DeltaCodimension
attribute [local instance] CameralJetCoordinates.finite CameralJetCoordinates.add
  CameralJetCoordinates.mod CameralJetCoordinates.finV LinearJetFiber.addV LinearJetFiber.modV
  LinearJetFiber.finV LinearJetFiber.addW LinearJetFiber.modW
open CategoryTheory.Limits

variable {k Ω : Type u} [Field k] [Field Ω]

namespace LinearJetFiber
open MvPolynomial

/-- Every field-valued point supported on the prescribed affine fibre is
represented by a vector satisfying the original equations. -/
theorem vector_of_specializes [Algebra k Ω] (F : LinearJetFiber k)
    (b : sp Ω ⟶ sp (MvPolynomial F.σ k))
    (hb : b ≫ Spec.algebraMap k (MvPolynomial F.σ k) = Spec.algebraMap k Ω)
    (hs : F.generic ⤳ b (IsLocalRing.closedPoint Ω)) :
    ∃ v : Ω ⊗[k] F.V, F.ev.baseChange Ω v = (1 : Ω) ⊗ₜ[k] F.value ∧ F.vector v = b := by
  let g : MvPolynomial F.σ k →ₐ[k] Ω := Spec.homEquivAlgHom ⟨b, hb⟩
  have eg : Spec.map (CommRingCat.ofHom g.toRingHom) = b :=
    congrArg Subtype.val (Spec.homEquivAlgHom.symm_apply_apply ⟨b, hb⟩)
  let f := aeval (R := k) F.coordinate
  have hker : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom := by
    rw [← eg, ← PrimeSpectrum.le_iff_specializes] at hs
    intro a ha
    have hx := hs ha
    change g a ∈ (IsLocalRing.closedPoint Ω).asIdeal at hx
    rwa [Ideal.eq_bot_of_prime (IsLocalRing.closedPoint Ω).asIdeal, Ideal.mem_bot] at hx
  let q := AlgHom.liftOfSurjective f F.coordinate_surjective g hker
  have eq : q.comp f = g := AlgHom.liftOfSurjective_comp _ _ _ _
  refine ⟨F.parametrize (q ∘ X), F.prescribed _, ?_⟩
  rw [← map_apply, ← aeval_unique q, map, ← Spec.map_comp, ← eg, ← eq]
  rfl

end LinearJetFiber

variable {X : Over (sp k)} {n N : ℕ}

namespace CameralJetCoordinates
variable {C : Over X.left} (J : CameralJetCoordinates X C n N)

/-- Underlying closed points of the marked geometric discs. -/
def markedSupport : Set X.left := ⋃ i, Set.range (J.δ i).point

theorem point_base {K : Type u} [Field K] {t : sp K ⟶ sp k} (δ : FormalDisc X t) :
    δ.point ≫ X.hom = t := by
  have he : (family X (Over.mk t)).hom ≫ X.hom = projection X (Over.mk t) ≫ t :=
    pullback.condition.symm
  rw [FormalDisc.point, FormalDisc.toCurve, Category.assoc, Category.assoc, he,
    ← Category.assoc δ.map, δ.over, ← Category.assoc, ← Spec.map_comp]
  have hid : CommRingCat.ofHom (PowerSeries.C (R := K)) ≫
      CommRingCat.ofHom PowerSeries.constantCoeff = 𝟙 _ := by ext a : 2; simp
  rw [hid, Spec.map_id, Category.id_comp]

theorem isClosed_markedSupport [IsSeparated X.hom] : IsClosed J.markedSupport := by
  apply isClosed_iUnion_of_finite
  intro i
  have : IsIntegralHom ((J.δ i).point ≫ X.hom) := by
    rw [point_base, Spec.algebraMap, IsIntegralHom.SpecMap_iff]
    change (algebraMap k (AlgebraicClosure k)).IsIntegral
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have : IsIntegralHom (J.δ i).point := IsIntegralHom.of_comp _ X.hom
  exact (J.δ i).point.isClosedMap.isClosed_range

end CameralJetCoordinates

namespace CameralChartData
attribute [local instance] affine finiteI characters cocharacters freeM finiteM freeN finiteN red
  group finiteΘ finiteP etale onto finite_weylGroup
variable (H : CameralChartData.{u,v,w,z} X) {D : LineBundle X.left}
    (J : CameralJetCoordinates X (H.E.twistedBase D) n N)
    (h : Function.Surjective J.ev) (w₀ : J.Index → k)
    (e : (schemeYoneda (sp k)).obj (J.ambient h w₀) ≅ base X (H.E.twistedBase D))

/-- The parameters whose fibres have simple discriminant outside the support
of the marked discs, expressed by excluding a projection. -/
def simpleParameters : Set (J.ambient h w₀).left :=
  (projection X (J.ambient h w₀) ''
    ((H.simpleLocus e : Set _)ᶜ ∩ (family X (J.ambient h w₀)).hom ⁻¹' J.markedSupportᶜ))ᶜ

private theorem constructible_open {Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Y]
    (U : Set Y) (hu : IsOpen U) : IsConstructible U := by
  have ha : TopologicalSpace.NoetherianSpace Y := AlgebraicGeometry.IsNoetherian.noetherianSpace
  have : QuasiSeparatedSpace Y := ⟨fun _ _ _ _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  exact (TopologicalSpace.NoetherianSpace.isCompact U).isConstructible hu

theorem isConstructible_simpleParameters [Smooth X.hom] [IsProper X.hom] :
    IsConstructible (H.simpleParameters J h w₀ e) := by
  let π := projection X (J.ambient h w₀)
  have : IsLocallyNoetherian (J.ambient h w₀).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of (MvPolynomial (J.fiber h w₀).σ k))))
  have : IsNoetherian (family X (J.ambient h w₀)).left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian π
      __ := QuasiCompact.compactSpace_of_compactSpace π }
  have aux (U : Set (family X (J.ambient h w₀)).left) (ho : IsOpen U) : IsConstructible U :=
    constructible_open U ho
  apply IsConstructible.compl
  apply Scheme.Hom.isConstructible_image
  exact (aux _ (H.simpleLocus e).isOpen).compl.inter (aux _
      (J.isClosed_markedSupport.isOpen_compl.preimage (family X (J.ambient h w₀)).hom.continuous))

variable {H J h w₀ e}

private theorem geometric_lift {Y : Scheme.{u}} (y : Y) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (x : sp Ω ⟶ Y),
      x (IsLocalRing.closedPoint Ω) = y := by
  let Ω := AlgebraicClosure (Y.residueField y)
  let x := Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) Ω)) ≫ Y.fromSpecResidueField y
  have hx : x (IsLocalRing.closedPoint Ω) = y := Scheme.fromSpecResidueField_apply y _
  exact ⟨Ω, inferInstance, inferInstance, x, hx⟩

/-- Generic simplicity rules out every point of the projected bad locus
above the generic point of the prescribed affine fibre. -/
theorem SimpleGeneric.mem_simpleParameters [Smooth X.hom] (hg : H.SimpleGeneric J h w₀ e) :
    (J.fiber h w₀).generic ∈ H.simpleParameters J h w₀ e := by
  rintro ⟨y, ⟨hbad, haway⟩, hy⟩
  let S := J.ambient h w₀
  obtain ⟨Ω, _, _, x, hx⟩ := geometric_lift y
  let b := x ≫ projection X S
  have hb : b (IsLocalRing.closedPoint Ω) = (J.fiber h w₀).generic := by
    unfold b
    rw [Scheme.Hom.comp_apply, hx]
    exact hy
  let : Algebra k Ω := (Spec.preimage (b ≫ S.hom)).hom.toAlgebra
  have ho' : b ≫ S.hom = Spec.algebraMap k Ω := (Spec.map_preimage _).symm
  obtain ⟨v, hv, hvb⟩ := (J.fiber h w₀).vector_of_specializes b ho' (specializes_of_eq hb.symm)
  let χ : AlgebraicClosure k →ₐ[k] Ω := IsAlgClosed.lift
  have good : H.SimpleAway J h w₀ e b χ := by
    rw [← hvb]
    exact hg.2 Ω v hv (by rw [hvb]; exact hb) χ
  apply hbad
  rw [← hx]
  apply (H.mem_simpleLocus e x b rfl).mpr
  apply good
  · have hproj : (family X S).hom ≫ X.hom = projection X S ≫ S.hom := pullback.condition.symm
    change (x ≫ (family X S).hom) ≫ X.hom = (x ≫ projection X S) ≫ S.hom
    rw [Category.assoc, Category.assoc, hproj]
  · rintro ⟨i, hi⟩
    apply haway
    change (family X S).hom y ∈ J.markedSupport
    rw [← hx, ← Scheme.Hom.comp_apply, ← hi]
    exact Set.mem_iUnion.mpr ⟨i, _, rfl⟩

/-- Membership tests every field-valued point above the parameter. -/
theorem simpleAt_of_mem [Smooth X.hom] {b : sp Ω ⟶ (J.ambient h w₀).left}
    (hb : b (IsLocalRing.closedPoint Ω) ∈ H.simpleParameters J h w₀ e)
    (x : sp Ω ⟶ X.left) (hx : x ≫ X.hom = b ≫ (J.ambient h w₀).hom)
    (ha : x (IsLocalRing.closedPoint Ω) ∉ J.markedSupport) :
    H.SimpleAt (pointSection e b rfl) x := by
  let S := J.ambient h w₀
  let y : sp Ω ⟶ (family X S).left := pullback.lift b x hx.symm
  have hy : y ≫ projection X S = b := pullback.lift_fst _ _ _
  have hy' : y ≫ (family X S).hom = x := pullback.lift_snd _ _ _
  rw [← hy']
  apply (H.mem_simpleLocus e y b hy).mp
  by_contra hn
  apply hb
  refine ⟨y (IsLocalRing.closedPoint Ω), ⟨hn, ?_⟩, ?_⟩
  · change (family X S).hom (y (IsLocalRing.closedPoint Ω)) ∉ J.markedSupport
    rwa [← Scheme.Hom.comp_apply, hy']
  · change projection X S (y (IsLocalRing.closedPoint Ω)) = _
    rw [← Scheme.Hom.comp_apply, hy]

/-- A nonempty relative open of the prescribed affine fibre on which the
simple zero test holds away from the marked support. -/
theorem SimpleGeneric.open_simple [Smooth X.hom] [IsProper X.hom]
    (hg : H.SimpleGeneric J h w₀ e) :
    ∃ O : (J.ambient h w₀).left.Opens, J.HasSection h w₀ O ∧
      ∀ y ∈ O, (J.fiber h w₀).generic ⤳ y → y ∈ H.simpleParameters J h w₀ e := by
  obtain ⟨O, ho, hO⟩ := LinearJetFiber.constructible_germ (J.fiber h w₀).generic
    (H.isConstructible_simpleParameters J h w₀ e)
  exact ⟨O, J.hasSection_of_generic h w₀ O ho, fun y hy hs =>
    (hO y hy hs).mpr hg.mem_simpleParameters⟩

end CameralChartData
end Langlands.Ngo.Nonstandard

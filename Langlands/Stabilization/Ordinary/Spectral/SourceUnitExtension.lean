import Langlands.Stabilization.Ordinary.Spectral.SourceStableExtension
import Langlands.Stabilization.Ordinary.RealizedEnlargement
import Langlands.Stabilization.Ordinary.RealizedDiscrete

/-! # The geometric image of spherical extension of a discrete test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.TraceFormula.Ordinary CentralFibre
open Langlands.Stabilization.Ordinary.RealizedLevels Langlands.Stabilization.Ordinary.RealizedTests

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteDomain

universe w a b c
attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {Lv : TransferLevels G}
section Component
variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {i : G.Index}
  {A : CentralDatum F (G.component i).G} {L M : A.Level}

private abbrev outside (L : A.Level) (x : AdelicGroupPoints F (G.component i).G) : ℂ :=
  awayUnit L.K (awayCenter L.V A.Z) (A.ζ.comp (awayInclusion L.V A.Z))
    (awayPart F (G.component i).G L.V x)

private theorem outside_insert (p : localDomain M.V A.Z) :
    outside M (levelInclusion M p).val = 1 := by
  have he : awayPart F (G.component i).G M.V (levelInclusion M p).val = 1 := by
    apply Subtype.ext
    change (ofPlaces F (G.component i).G M.V (atPlaces F (G.component i).G M.V
      (ofPlaces F (G.component i).G M.V p.val)))⁻¹ * ofPlaces F (G.component i).G M.V p.val = 1
    rw [atPlaces_ofPlaces, inv_mul_cancel]
  unfold outside
  rw [he]
  simpa using awayUnit_mul (ζ := A.ζ.comp (awayInclusion M.V A.Z)) M.unramified M.K.one_mem 1

private theorem inserted_points {V W : Finset (Place F)} (h : V ⊆ W)
    (y : G.ComponentPoints W (G.indices W i)) :
    localPoints i V (ofPlaces F (G.component i).G W (points G W i y)) =
      (show G.ComponentPoints V (G.indices V i) from fun v => y ⟨v.val, h v.property⟩) := by
  funext v
  apply toPlacePoints_injective ((G.localization v.val).component i)
  exact (toPlacePoints_atPlace _ _).trans (atPlace_ofPlaces F _ W ⟨v.val, h v.property⟩ _)

private theorem component_enlarge (hA : Matches Z ζ i A) {V W : Finset (Place F)}
    (ev : L.V = V) (ew : M.V = W) (h : V ⊆ W)
    (ha : ∀ w, Sum.inl w ∈ V) (hl : OutsideFits (coordinates Lv ζ) i L)
    (hm : OutsideFits (coordinates Lv ζ) i M)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ W → Sum.inr p ∉ V → (Lv.tests ζ).Good p)
    (f : L.space) (y : Z.domain W (G.indices W i)) :
    (L.adelic f).val (levelInclusion M (ew.symm ▸ domainEquiv hA (fun w => h (ha w)) y)) =
      (if hx : (fun v : ↥V => y.val ⟨v.val, h v.property⟩) ∈ Z.domain V (G.indices V i) then
        f.val (ev.symm ▸ domainEquiv hA ha ⟨_, hx⟩) else 0) *
      (LocalLabels.ofLevels Lv ζ).units (W \ V) ⟨G.indices (W \ V) i,
        fun v => y.val ⟨v.val, Finset.sdiff_subset v.property⟩⟩ := by
  subst V W
  let p := domainEquiv hA (fun w => h (ha w)) y
  let x := levelInclusion M p
  let z : G.ComponentPoints L.V (G.indices L.V i) := fun v => y.val ⟨v.val, h v.property⟩
  have he := units_mul_outside hA h ha hl hm hg x.val
  change (LocalLabels.ofLevels Lv ζ).units (M.V \ L.V) ⟨_, localPoints i _
      (ofPlaces F (G.component i).G M.V (points G M.V i y.val))⟩ * outside M x.val = outside L x.val at he
  rw [inserted_points Finset.sdiff_subset, outside_insert p, mul_one] at he
  have hr : atPlaces F (G.component i).G L.V x.val = points G L.V i z := by
    funext v
    exact atPlace_ofPlaces F _ M.V ⟨v.val, h v.property⟩ (points G M.V i y.val)
  rw [L.adelic_apply, extend_apply]
  change extendByZero (localDomain L.V A.Z) f.val (atPlaces F (G.component i).G L.V x.val) *
    outside L x.val = _
  rw [hr, ← he]
  congr 1
  split_ifs with hx
  · exact extendByZero_of_mem f.val ((hA.mem_localDomain ha z).mpr hx)
  · exact extendByZero_of_notMem f.val (mt (hA.mem_localDomain ha z).mp hx)

end Component

open DiscreteCoverage
variable {D : DiscreteSystem.{w} G} {L M : D.Level}

/-- Compatibility of both discrete levels with a single system of transfer
levels, with good spherical units at every newly adjoined place. -/
structure SphericalRefinement (Lv : TransferLevels G) (L M : D.Level) : Prop extends Refines L M where
  source : Discrete.CompatibleLevel Lv L
  target : Discrete.CompatibleLevel Lv M
  good : ∀ p : FinitePlace F, Sum.inr p ∈ M.V → Sum.inr p ∉ L.V → (Lv.tests D.ζ).Good p

namespace SphericalRefinement

variable (r : SphericalRefinement Lv L M)

/-- The spherical formula acts on every projected test at the original level. -/
theorem geometric_enlarge (f : L.Tests) :
    geometric M (r.toRefines.enlarge f) = enlarge Lv D.ζ r.le (geometric L f) := by
  funext y
  obtain ⟨⟨i, y⟩, rfl⟩ := (reindex M).surjective y
  change geometric M _ ⟨G.indices M.V i, y⟩ = _
  rw [geometric_apply]
  refine (component_enlarge (matches_component D i) (L.places i) (M.places i) r.le L.arch
    (r.source i) (r.target i) r.good (f i) y).trans ?_
  change _ = enlarge Lv D.ζ r.le (geometric L f) ⟨G.indices M.V i, y⟩
  unfold enlarge
  dsimp only
  congr 1
  split_ifs with hx hy hz
  · exact (geometric_apply L f i ⟨_, hx⟩).symm
  · exact (hy hx).elim
  · exact (hx hz).elim
  · rfl

variable {N : Model L} {C : CoefficientFamilies.{0,a,b,c} N.basis}
  {Y : (N.geometricCase C).Enlargement M.V} {g : Y.P.tests}

theorem isTensorExtension
    (hu : g.val = (LocalLabels.ofLevels Lv D.ζ).units (M.V \ L.V)) :
    Model.IsTensorExtension r.toRefines Y g := by
  intro f
  exact (r.geometric_enlarge f).trans (enlarge_eq_tensor Lv D.ζ Y.P (N.realize f) g hu)

theorem extendsRows {hm : ∀ f, geometric M f ∈ Y.T.space}
    (hu : g.val = (LocalLabels.ofLevels Lv D.ζ).units (M.V \ L.V))
    (P : Y.RegularProducts) (Q : Y.D.RegularNormalization) :
    N.ExtendsRows (Model.enlarged Y hm) r.toRefines :=
  (r.isTensorExtension hu).extendsRows P Q

end SphericalRefinement
end Langlands.Stabilization.Ordinary.Spectral.DiscreteDomain

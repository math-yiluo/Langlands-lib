import Langlands.Endoscopy.Rigid.Global.AdjointTorusLift
import Langlands.Endoscopy.Rigid.Global.CentralAdjustment
import Langlands.Endoscopy.Global.DerivedDimensionReductionProof
import Langlands.Endoscopy.Global.Coefficient
import Langlands.Stabilization.Elliptic.DualModelCentreProof
import Langlands.Stabilization.StandardModel.MatrixTorusConjugacyProof
import Langlands.Stabilization.StandardModel.MatrixSemisimpleTorus

/-! # A common lift and place-dependent central factorizations -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data DualTorusLift
open Stabilization.Elliptic Stabilization.StandardModel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type} [Field F] {G Q : GroupScheme (Spec (CommRingCat.of F))}
  {p : G ⟶ Q} {M : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {W : Type} [Group W] [TopologicalSpace W] {π : W →* Gal(AlgebraicClosure F/F)}
  {V : Type} {Wv : V → Type} [∀ i, Group (Wv i)] [∀ i, TopologicalSpace (Wv i)]
  {f : ∀ i, Wv i →ₜ* W} (D : GlobalStandardEndoscopicDatum (M.weilPullback π) f)
  (m : DualModel F G M) (a : CompatibleChoices p)

local notation "K" => AlgebraicClosure F

/-- The conjugator gives coordinates for `s` in the selected dual torus.
The lift to the simply connected dual torus agrees on the coroot lattice.
All these choices precede the choice of a place. -/
structure CommonLift where
  g : ComplexGL M.n
  mem : g ∈ M.dual
  s : TorusDualPoints a.source
  image : m.embed a.source s = g * id (α := ComplexGL M.n) D.datum.s * g⁻¹
  sc : TorusDualPoints a.target
  above : Above (a.source.corootImage K) a.adjointLattice s sc

namespace CommonLift

/-- The matrix input used for existence is containment of a semisimple
element in a maximal torus of a connected algebraic group. -/
theorem nonempty (hp : IsAdjointQuotient p) (hss : MatrixSemisimpleMaximalTorusStatement) :
    Nonempty (CommonLift D m a) := by
  let s : ComplexGL M.n := D.datum.s
  have hs : s ∈ M.dual := by
    have h : s * (1 : ComplexGL M.n)⁻¹ ∈ (M.weilPullback π).dual := D.datum.s_mem
    rwa [dual_weilPullback, inv_one, mul_one] at h
  obtain ⟨T, hT, hsT⟩ := hss M.dual m.algebraic M.connected s hs D.datum.semisimple
  obtain ⟨_, _, ⟨P, w, hw⟩, hcent, _⟩ := m.isDual a.source
  obtain ⟨hfree, hfin⟩ := Langlands.Endoscopy.Global.Realization.choice_lattice_free_finite a.source
  have hmax := DualRealization.isMaximalMatrixTorus_of_centralizer
    (DualRealization.isMatrixTorus_range (Module.finBasis ℤ _) _ P w hw) hcent
  obtain ⟨g, hg, hgT⟩ := matrixMaximalTorusConjugacy M.dual m.algebraic M.connected
    T _ hT hmax
  obtain ⟨u, hu⟩ := (hgT s).mp hsT
  obtain ⟨t, ht⟩ := a.exists_scLift hp u
  exact ⟨g, hg, u, hu, t, ht⟩

variable {D m a} (l : CommonLift D m a) {i : V}
  (c : CentralAdjustment (D.localizeStandard i))

/-- Local choices for a fixed global lift and a fixed local coboundary. -/
structure LocalFactors where
  z : TorusDualPoints a.source
  image : m.embed a.source z = c.multiplier
  parts : Factors (a.source.corootImage K) a.adjointLattice
    (adjustment a.adjointLattice l.s l.sc z)

theorem multiplier_mem : (c.multiplier : ComplexGL M.n) ∈ Data.center M := by
  have h : (c.multiplier : ComplexGL M.n) ∈
      Data.center ((M.weilPullback π).weilPullback (f i).toMonoidHom) := c.central
  rwa [center_weilPullback, center_weilPullback] at h

/-- Every local adjustment admits factors with the prescribed common lift. -/
theorem localFactors_nonempty [NumberField F] (hp : IsAdjointQuotient p) :
    Nonempty (l.LocalFactors c) := by
  obtain ⟨z, hz⟩ := Langlands.Endoscopy.Global.center_le_range_embed (dm := m) a.source
    (multiplier_mem c)
  have hsc := (dualModelCentre m hp.isConnectedReductive a.source z).mp
    (hz.symm ▸ multiplier_mem c)
  have htriv : ∀ x ∈ a.source.corootImage K, z (ofAdd x) = 1 := by
    rintro _ ⟨y, rfl⟩
    exact DFunLike.congr_fun hsc (ofAdd y)
  obtain ⟨parts⟩ := a.exists_adjustmentFactors hp l.above htriv
  exact ⟨z, hz, parts⟩

namespace LocalFactors

variable {l c} (r : l.LocalFactors c)

/-- Projection of the product of the lifted point, the simply connected
central factor and the connected central factor. -/
def projected : TorusDualPoints a.source :=
  derived a.adjointLattice (l.sc * r.parts.sc) *
    r.parts.connected.comp (freeProjection (a.source.corootImage K)).toAddMonoidHom.toMultiplicative

theorem projected_eq : r.projected = r.z * l.s := by
  apply MonoidHom.ext
  intro x
  exact adjusted_image _ _ r.parts x.toAdd

/-- The projected point is the adjusted element in the *same* torus
coordinates as the global point. -/
theorem projected_image :
    m.embed a.source r.projected = l.g * id (α := ComplexGL M.n) c.element * l.g⁻¹ := by
  have hc := Subgroup.mem_centralizer_iff.mp (multiplier_mem c).2 l.g l.mem
  rw [projected_eq, map_mul, r.image, l.image]
  let u : ComplexGL M.n := c.multiplier
  let s : ComplexGL M.n := D.datum.s
  change u * (l.g * s * l.g⁻¹) = l.g * (u * s) * l.g⁻¹
  change l.g * u = u * l.g at hc
  rw [← mul_assoc, ← mul_assoc, ← hc, mul_assoc l.g]

theorem projected_datum (h : CenterSemisimple ((M.weilPullback π).weilPullback
    (f i).toMonoidHom)) :
    l.g⁻¹ * m.embed a.source r.projected * l.g = (c.datum h).s := by
  rw [r.projected_image, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
  rfl

end LocalFactors

end CommonLift

end Langlands.Endoscopy.Rigid.Global

import Langlands.Endoscopy.Weighted.EllipticCenterGeometry
import Langlands.Endoscopy.Weighted.BarredProjectionProof
import Langlands.Endoscopy.Weighted.DualTorusPlacementProof
import Langlands.Endoscopy.Weighted.EllipticLiftCentersProof
import Langlands.Endoscopy.Weighted.EllipticParametersProof
import Langlands.Endoscopy.Weighted.LeviCentralizerSpacesProof

/-! # The fixed centre diagram at a common elliptic parameter: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u v w

variable {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]

/-- A real direction of a subgroup restricts to a real direction of its image
under the dual projection. -/
theorem restrictDirections_mem_torusDirections_map (f : B.Y →+ D.Y)
    {S : Subgroup (DualTorus D)} {v : DualDirections D} (hv : v ∈ torusDirections D S) :
    restrictDirections (D := D) (B := B) f v ∈
      torusDirections B (S.map (dualProjection (D := D) (E := B) f)) :=
  fun y hy => hv (f y) fun t ht => hy _ ⟨t, ht, rfl⟩

namespace EllipticCenterGeometry

variable {E : Type u} {Λ : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ}
  (C : EllipticCenterGeometry D K B Γ X)

/-- Every barred projection is the composite `τ_ad` of the two lattice maps. -/
theorem proj_τ (L : Λ) : (X.proj L).τ = dualProjection (D := D) (E := B) C.f := by
  rw [C.proj L, BarredProjection.τad, C.first L, C.second L]
  rfl

/-- The coordinate map `a` is `h` followed by restriction along `f`. -/
theorem map_a (U : Submodule ℝ E) :
    U.map C.a = (U.map C.h).map (restrictDirections (D := D) (B := B) C.f) :=
  Submodule.map_comp C.h _ U

/-- Images under the injective map `h` determine the subspaces. -/
theorem map_h_le_iff {U V : Submodule ℝ E} : U.map C.h ≤ V.map C.h ↔ U ≤ V :=
  Submodule.map_le_map_iff_of_injective C.injective U V

/-- Images under the injective map `h` determine the subspaces. -/
theorem map_h_eq_iff {U V : Submodule ℝ E} : U.map C.h = V.map C.h ↔ U = V :=
  (Submodule.map_injective_of_injective C.injective).eq_iff

section Placement

variable (hP : DualTorusPlacementStatement D Γ)
include hP

/-- The endoscopic Levi centre lies in the fixed centre of `M'_ε`. -/
theorem M'_le_epsilonBase : X.twisted.M' ≤ C.Mε.fixed := by
  rw [C.twisted.fixM']
  exact hP _ _ C.inLevi

/-- The induced centre lies in the fixed centre of every `L^ε`. -/
theorem induced_le_Z (q : X.twisted.toLiftCoset.Lift) (l : X.Epsilon q) :
    X.twisted.induced q ≤ C.Z q l := by
  rw [C.twisted.fixGs q]
  exact hP _ _ (C.inAmbient q l)

end Placement

include C in
/-- The twisted part of `EllipticLiftCentersStatement` for the twisted family. -/
theorem twisted_spec :
    torusDirections D X.twisted.fixedM = torusDirections D X.twisted.M' ∧
      dualNeutral D X.twisted.fixedM = dualNeutral D X.twisted.M' ∧
      (dualNeutral D X.twisted.M').relIndex X.twisted.M' ≠ 0 ∧
      ∀ q, torusDirections D X.twisted.fixedG ≤ torusDirections D (X.twisted.induced q) ∧
        (centerIndex X.twisted.G (X.twisted.induced q) ≠ 0 ↔
          torusDirections D X.twisted.fixedG = torusDirections D (X.twisted.induced q)) :=
  ((ellipticLiftCenters D Γ).2 X.twisted C.twisted C.twistedLevis).1 C.twistedData

include C in
/-- The ordinary part of `EllipticLiftCentersStatement` for each barred family. -/
theorem barred_spec (L : Λ) :
    (X.barred L).M ≤ (X.barred L).M' ∧ ∀ p, (X.barred L).G ≤ (X.barred L).induced p ∧
      (X.barred L).M' = (X.barred L).induced p ⊔ (X.barred L).M :=
  ((ellipticLiftCenters B Γ).2 (X.barred L) (C.barred L) (C.barredLevis L)).2 (C.ordinary L)

section Compatible

/-- The inclusions, sections and ellipticity tests of `EllipticDiagram.Compatible`. -/
theorem compatible (hP : DualTorusPlacementStatement D Γ) (hS : LeviCentralizerSpaces X C.a) :
    X.Compatible := by
  obtain ⟨-, -, hl, he, hf, hb, hs, hbe⟩ := leviCentralizerSpaces.{u,v,w} D B E Λ X C.a hS
  have tw := C.twisted_spec
  have base_le : ∀ q, X.aG ≤ X.aGs q := fun q =>
    C.map_h_le_iff.mp (by rw [C.ambient, C.induced]; exact (tw.2.2.2 q).1)
  have gs_le : ∀ q, X.aGs q ≤ X.aM := fun q =>
    C.map_h_le_iff.mp (by
      rw [C.induced, C.levi]
      exact torusDirections_mono (leviCenterProduct D _ _ (C.twistedLevis.induced q)).2.2.1)
  have m_le : X.aM ≤ X.aR :=
    C.map_h_le_iff.mp (by
      rw [C.levi, C.epsilonBase]
      exact torusDirections_mono (C.M'_le_epsilonBase hP))
  refine
    { base_le := base_le
      base_le_l := fun L => ?_
      gs_le := gs_le
      gs_le_eps := fun q l => C.map_h_le_iff.mp (by
        rw [C.induced, C.epsilon]
        exact torusDirections_mono (C.induced_le_Z hP q l))
      m_le := m_le
      l_le := hl
      eps_le := he
      determines := hS.uniqueBar
      section_eq := hs
      forward_le := hf
      backward_le := fun q l => (hb q l).le
      twisted_elliptic := fun q => (tw.2.2.2 q).2.trans (by
        rw [← C.ambient, ← C.induced]
        exact C.map_h_eq_iff)
      barred_elliptic := hbe }
  intro x hx
  rw [← hS.bar L]
  refine ⟨m_le (gs_le _ (base_le X.twisted.toLiftCoset.base hx)), fun y _ hy => ?_⟩
  have h1 : C.h x ∈ torusDirections D X.twisted.fixedG := by
    rw [← C.ambient]
    exact Submodule.mem_map_of_mem hx
  have hax : C.a x ∈ (X.aL L).map C.a := by
    rw [hS.ambient L, (C.ordinary L).G]
    refine torusDirections_mono ?_ (restrictDirections_mem_torusDirections_map C.f h1)
    rw [Subgroup.map_le_iff_le_comap, ← C.proj_τ L]
    exact (X.proj L).ambient
  obtain ⟨u, hu, hux⟩ := hax
  rw [← hux]
  exact hy u hu

end Compatible

/-! ### The barred projection -/

/-- If the real spaces of `M'` and of the barred Levi span `𝔞_R`, then the barred
projection satisfies the spanning condition of `BarredProjection`. -/
theorem spans (L : Λ) (hsum : X.aM ⊔ X.aL L = X.aR) : (C.projection L).Spans := by
  unfold BarredProjection.Spans
  rw [← C.barredBase L, ← C.barredSpace L, C.source L, C.twisted_spec.1, ← C.levi, C.first L,
    ← hsum, Submodule.map_sup, Submodule.map_sup]

include C in
/-- The product of fixed centres required by `EllipticDiagram.CenterProduct`. -/
theorem centerProduct (hB : BarredProjectionStatement D K B) : X.CenterProduct := by
  intro L hsum _
  have hle : (C.projection L).F ≤ (C.projection L).Rad.comap (C.projection L).τad := by
    rw [C.source L, C.targetR L, ← C.proj L]
    exact (X.proj L).levi
  have h := (hB _ (C.spans L hsum)).2.2 hle
  rw [C.targetR L, C.targetL L, C.source L, ← C.proj L] at h
  exact h

/-! ### The fixed centre diagram -/

include C in
/-- The fixed Levi centre is the product of the fixed ambient centre and the identity
component of the endoscopic Levi centre. -/
theorem fixedM_eq : X.twisted.fixedM = X.twisted.fixedG ⊔ dualNeutral D X.twisted.M' := by
  rw [← C.twisted_spec.2.1]
  exact (leviCenterProduct D _ _ C.twistedLevis.original).2.2.2

/-- The induced centre lies in the fixed centres of `L^ε` and of `M'`. -/
theorem Gs_le (hP : DualTorusPlacementStatement D Γ) (q : X.twisted.toLiftCoset.Lift)
    (l : X.Epsilon q) : X.twisted.induced q ≤ (C.Lε q l).fixed ⊓ X.twisted.M' :=
  le_inf (C.induced_le_Z hP q l) (leviCenterProduct D _ _ (C.twistedLevis.induced q)).2.2.1

/-- The fixed centre of `M'_ε` is the product of the fixed centre of `L^ε` and its own
identity component. -/
theorem Mε_eq (q : X.twisted.toLiftCoset.Lift) (l : X.Epsilon q) :
    C.Mε.fixed = (C.Lε q l).fixed ⊔ dualNeutral D C.Mε.fixed :=
  (leviCenterProduct D _ _ (C.epsilonLevis q l)).2.2.2

variable [FiniteDimensional ℝ E]

/-- A nonzero barred determinant makes the real spaces of `M'` and of the barred Levi
complementary in `𝔞_R` over `𝔞_G`. -/
theorem complementary (hP : DualTorusPlacementStatement D Γ)
    (hB : BarredProjectionStatement D K B) (hS : LeviCentralizerSpaces X C.a) (L : Λ)
    (hd : X.dI L ≠ 0) : X.aM ⊔ X.aL L = X.aR ∧ X.aM ⊓ X.aL L = X.aG :=
  (ellipticParameters (DualTorus D) (DualTorus B) E Λ X (C.compatible hP hS)
    (C.centerProduct hB)).2.2.2.2.2.2.1 L hd

/-- At a common parameter `𝔞_R` is the sum of the real spaces of `M'` and `L^ε`. -/
theorem epsilon_sum (hP : DualTorusPlacementStatement D Γ)
    (hB : BarredProjectionStatement D K B) (hS : LeviCentralizerSpaces X C.a) (x : X.Common) :
    X.aR = X.aM ⊔ X.aε x.val.1 (X.forward x.val.1 x.val.2) := by
  have hc := C.compatible hP hS
  refine le_antisymm ?_ (sup_le hc.m_le (hc.eps_le _ _))
  rw [← (C.complementary hP hB hS x.val.2 x.property.2.2.1).1]
  exact sup_le_sup_left (hc.forward_le _ _) _

/-- Equation (18): `T₀ = V U` for the identity components. -/
theorem T₀_eq (hP : DualTorusPlacementStatement D Γ)
    (hB : BarredProjectionStatement D K B) (hS : LeviCentralizerSpaces X C.a) (x : X.Common) :
    dualNeutral D C.Mε.fixed = dualNeutral D X.twisted.M' ⊔
      dualNeutral D (C.Lε x.val.1 (X.forward x.val.1 x.val.2)).fixed := by
  have hR := realDualTorus D D
  obtain ⟨kMε, kZ, -, -⟩ :=
    leviCenterProduct D _ _ (C.epsilonLevis x.val.1 (X.forward x.val.1 x.val.2))
  obtain ⟨kM', -, -, -⟩ := leviCenterProduct D _ _ (C.twistedLevis.induced x.val.1)
  rw [(hR.2.2.2 _ kMε).1, (hR.2.2.2 _ kM').1, (hR.2.2.2 _ kZ).1, ← hR.1]
  congr 1
  rw [← C.epsilonBase, ← C.levi, ← C.epsilon, ← Submodule.map_sup, ← C.epsilon_sum hP hB hS x]

/-- The barred fixed Levi centre is generated by the barred ambient centre and the
projected identity component of the endoscopic Levi centre. -/
theorem barR_eq (hP : DualTorusPlacementStatement D Γ)
    (hB : BarredProjectionStatement D K B) (hS : LeviCentralizerSpaces X C.a) (L : Λ)
    (hd : X.dI L ≠ 0) :
    (X.barred L).M = (X.barred L).G ⊔
      (dualNeutral D X.twisted.M').map (dualProjection (D := D) (E := B) C.f) := by
  have h := (hB _ (C.spans L (C.complementary hP hB hS L hd).1)).2.1
  rw [C.targetR L, C.targetL L, C.source L, C.twisted_spec.2.1, BarredProjection.τad, C.first L,
    C.second L] at h
  rw [(C.ordinary L).M, (C.ordinary L).G]
  exact h

omit [FiniteDimensional ℝ E] in
/-- The projection carries the identity component of the fixed centre of `L^ε` into the
full fixed induced barred centre. -/
theorem neutral_Z_le (hS : LeviCentralizerSpaces X C.a) (q : X.twisted.toLiftCoset.Lift)
    (L : Λ) : dualNeutral D (C.Lε q (X.forward q L)).fixed ≤
      ((X.barred L).induced ((X.proj L).project q)).comap
        (dualProjection (D := D) (E := B) C.f) := by
  obtain ⟨-, kZ, -, -⟩ := leviCenterProduct D _ _ (C.epsilonLevis q (X.forward q L))
  rw [← Subgroup.map_le_iff_le_comap, ((realDualTorus D B).2.2.2 _ kZ).1,
    (realDualTorus D B).2.1, ← C.epsilon, ← C.map_a, hS.induced q L,
    ← ((realDualTorus B B).2.2.2 _ (hS.diagonalInduced q L)).1]
  exact dualNeutral_le B _

/-- The fixed centre diagram at a common parameter `x`. -/
def diagram (hP : DualTorusPlacementStatement D Γ) (hB : BarredProjectionStatement D K B)
    (hS : LeviCentralizerSpaces X C.a) (x : X.Common) :
    FixedCenterDiagram (DualTorus D) (DualTorus B) where
  τ := dualProjection (D := D) (E := B) C.f
  G := X.twisted.G
  M := X.twisted.M
  fixedG := X.twisted.fixedG
  fixedM := X.twisted.fixedM
  thetaTorus := dualNeutral D (twistFixed D C.twisted.θ)
  M' := X.twisted.M'
  Gs := X.twisted.induced x.val.1
  Mε := C.Mε.fixed
  Lε := C.Z x.val.1 (X.forward x.val.1 x.val.2)
  V := dualNeutral D X.twisted.M'
  T₀ := dualNeutral D C.Mε.fixed
  U := dualNeutral D (C.Z x.val.1 (X.forward x.val.1 x.val.2))
  barR := (X.barred x.val.2).M
  barH := (X.barred x.val.2).M'
  barL := (X.barred x.val.2).G
  barLs := (X.barred x.val.2).induced ((X.proj x.val.2).project x.val.1)
  fixedG_le := X.twisted.fixedG_le
  fixedM_le := X.twisted.fixedM_le
  fixedM_eq := C.fixedM_eq
  V_le := dualNeutral_le D _
  M'_le := C.M'_le_epsilonBase hP
  Gs_le := C.Gs_le hP _ _
  U_le := dualNeutral_le D _
  Mε_eq := C.Mε_eq _ _
  T₀_eq := C.T₀_eq hP hB hS x
  M_inter := ((inducedCenterIntersections D Γ).2 X.twisted C.twisted C.twistedData).1
  G_inter := ((inducedCenterIntersections D Γ).2 X.twisted C.twisted C.twistedData).2.1
  Gs_inter := ((inducedCenterIntersections D Γ).2 X.twisted C.twisted C.twistedData).2.2 _
  barL_le := ((C.barred_spec x.val.2).2 _).1
  barH_eq := ((C.barred_spec x.val.2).2 _).2
  barR_eq := C.barR_eq hP hB hS x.val.2 x.property.2.2.1
  τ_fixedG := by
    rw [(C.ordinary x.val.2).G, ← C.proj_τ x.val.2]
    exact (X.proj x.val.2).ambient
  τ_U := C.neutral_Z_le hS _ _

/-- The diagram realizes the centres of both descent sums and the connected centres. -/
theorem realizes_diagram (hP : DualTorusPlacementStatement D Γ)
    (hB : BarredProjectionStatement D K B) (hS : LeviCentralizerSpaces X C.a) (x : X.Common) :
    C.Realizes x (C.diagram hP hB hS x) := by
  obtain ⟨-, kZ, -, -⟩ :=
    leviCenterProduct D _ _ (C.epsilonLevis x.val.1 (X.forward x.val.1 x.val.2))
  exact
    { centers :=
        { projection := (C.proj_τ x.val.2).symm
          ambient := rfl
          levi := rfl
          fixedAmbient := rfl
          fixedLevi := rfl
          endoscopicLevi := rfl
          induced := rfl
          epsilonLevi := rfl
          barredLevi := rfl
          barredEndoscopic := rfl
          barredAmbient := rfl
          barredFixed := (C.ordinary x.val.2).G
          barredInduced := rfl }
      projection := rfl
      theta := rfl
      epsilon := rfl
      V := rfl
      T₀ := rfl
      U := rfl
      finiteV := C.twisted_spec.2.2.1
      finiteU := relIndex_dualNeutral_ne_zero (realDualTorus D D) kZ }

end EllipticCenterGeometry

/-- The statement follows from the contravariance of fixed centres under coroot
subsystems and the surjections of the barred projection. -/
theorem ellipticCenterGeometry_of {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
    (hP : DualTorusPlacementStatement D Γ) (hB : BarredProjectionStatement D K B)
    (E : Type u) (Λ : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : EllipticCenterGeometryStatement.{u,v,w} D K B Γ E Λ := by
  intro X C hS
  exact ⟨C.compatible hP hS, C.centerProduct hB,
    fun L hd => (hB _ (C.spans L (C.complementary hP hB hS L hd).1)).1,
    C.diagram hP hB hS, C.realizes_diagram hP hB hS⟩

/-- The common fixed-centre diagram at an elliptic parameter, for all universe
levels of the real space `E`, the index type `Λ` and the epsilon index types. -/
theorem ellipticCenterGeometry (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ]
    (E : Type u) (Λ : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : EllipticCenterGeometryStatement.{u,v,w} D K B Γ E Λ :=
  ellipticCenterGeometry_of (dualTorusPlacementStatement D Γ) (barredProjection D K B) E Λ

end Langlands.Endoscopy.Weighted

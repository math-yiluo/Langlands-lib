import Langlands.Endoscopy.Weighted.LeadingChambers

/-! # The compact weight integral and face character in common coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.LeadingFan

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard GMFamily
open Classical
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}
  {Z : ToralPoint D (AlgebraicClosure k)} {o : Y.LeadingInput d Z}
  {u : Transport T k} {w₀ v : ToralPoint D ℚ} {H : Inherited.Centralized o u w₀}
  {f : LeadingFan t S u e} {J : Residual t v}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance tg : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
private local instance bs : BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance lc : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
private local instance rm : MeasurableSpace (t.relative e S R) := borel _
private local instance rb : BorelSpace (t.relative e S R) := ⟨rfl⟩
private local instance em : MeasurableSpace (t.flat e ∅) := borel _
private local instance eb : BorelSpace (t.flat e ∅) := ⟨rfl⟩

namespace Charts

variable (A₁ : f.Charts H) (U : Y.At J)

/-- The compact integral expanded over the common faces and descent sections.
The original compact has its Haar mass in the offset factors. -/
def faceSum (l₀ : rationalPoints Y.M.G) (s : rationalPoints Y.C.G)
    (g : rationalPoints H.H.C.G) : ℂ :=
  descentFaceSum A₁.C f.RH f.aH f.q A₁.J g U.compact.K l₀ s g

/-- Apply the double sum formula directly to the vertices of the ambient chart. -/
theorem integral_eq_faceSum (hS : SplittingAtZeroStatement.{w})
    (l₀ : rationalPoints Y.M.G) (s : rationalPoints Y.C.G) (g : rationalPoints H.H.C.G) :
    ∫ x in (U.compact.K : Set (rationalPoints Y.C.G)),
      (arthurWeight volume (Y.parabolics.vertex (Y.M.project t e Y.height R)
        (rationalPoints.map H.j g * (s * x))) : ℂ) ∂(RationalLie.groupHaar Y.base.model) =
      A₁.faceSum U l₀ s g := by
  rw [← A₁.ambient]
  simp_rw [A₁.C.ambient.weight_vertex_isometry A₁.C.vertexMap (Y.M.project t e Y.height R)
    A₁.isometry.isometry A₁.isometry.vertexMap_eq]
  refine integral_weight_vertex_eq_sum_descentFaceWeight hS A₁.C f.hR' f.hb f.hR f.ha f.hba
    g (A₁.hunder g) (A₁.hH' g) (A₁.hH g) f.q f.hq f.hz f.ξ f.hξ A₁.J A₁.X g ?_
    U.compact.K U.compact.isOpen U.compact.isCompact l₀ s (fun _ _ => A₁.hpos _)

  intro Q hQ L hd c
  refine Eq.trans (congrArg (A₁.Hc g) ?_) (A₁.hX g Q hQ L hd c)
  exact (fun (δ ε : DecidableEq (t.flat e ∅)) (x y : Finset (t.flat e ∅)) =>
    show @Union.union _ (@Finset.instUnion _ δ) x y = @Union.union _ (@Finset.instUnion _ ε) x y
    from by rw [Subsingleton.elim δ ε]) _ _ _ _

end Charts

namespace Pair

variable {C : CentralizerChambers Y.base.model H.H.base.model H.j Y.i H.H.i f.r f.R₀ f.b f.a}
  {Q : Finset (t.flat e ∅)} (Dq : f.Pair H C Q) (U : Y.At J)

/-- The function of the centralizer Levi height on the common flat. -/
def character (n : rationalPoints Y.C.G) (h' : u.flat e (f.Tg Q ∩ T)) : ℂ :=
  Dq.G.faceCharacter U n f.r f.b Q (f.κ Q h')

/-- Read the shifted argument of the offset character as the point at
which to take the ambient height law. -/
theorem offsetCharacter_eq (l₀ : rationalPoints Y.M.G) (y : rationalPoints Y.C.G)
    (h' : u.flat e (f.Tg Q ∩ T)) :
    Dq.facePair.offsetCharacter C U.compact.K l₀ y (Dq.Hq.L.eval u e h') =
      Dq.character U (rationalPoints.map Y.i l₀⁻¹ * y) h' := by
  refine offsetCharacter_eq_faceCharacter C Dq.facePair U.compact.K l₀ y (Dq.Hq.L.eval u e h')
    Dq.G U (rationalPoints.map Y.i l₀⁻¹ * y)
    (LinearEquiv.ofBijective (Dq.G.L.eval t e) Dq.G.height).toEquiv ?_ (f.κ Q h') (Dq.hκ h')
  intro h
  unfold Inherited.Parabolic.mass
  change Dq.pair.Q.heightMass _ _ _ = _
  rw [Dq.ambient]
  rfl

/-- Evaluation on a cell with a right compact error, including the Haar mass. -/
theorem offsetFactor_eq (hInv : HeightDifferenceInvariantStatement.{u})
    (l₀ : rationalPoints Y.M.G) (s : rationalPoints Y.C.G) (g : rationalPoints H.H.C.G)
    (a k₀ : rationalPoints Y.C.G) (hk : k₀ ∈ U.compact.K)
    (hpos : rationalPoints.map H.j g * s = a * s * k₀) :
    C.offsetFactor Q U.compact.K l₀ s g = (RationalLie.groupHaar Y.base.model).real U.compact.K •
      Dq.character U (rationalPoints.map Y.i l₀⁻¹ * (a * s)) (Dq.Hq.heightVector g) := by
  rw [Dq.facePair.offsetFactor_eq_offsetCharacter C hInv H.H.C.redG U.compact.K
    U.compact.isOpen U.compact.isCompact l₀ s g a k₀ hk hpos, ← Dq.offsetCharacter_eq,
    Dq.Hq.eval_heightVector]
  change _ • Dq.facePair.offsetCharacter C _ _ _ (Dq.pair.Q'.height g) = _
  rw [Dq.centralizer]

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'} {o' : Y'.LeadingInput d Z}
  {H' : Inherited.Centralized o' u w₀}
  {C' : CentralizerChambers Y'.base.model H'.H.base.model H'.j Y'.i H'.H.i f.r f.R₀ f.b f.a}

/-- Under the height law, the character as a function on the common flat agrees
in the two fields for motions with the same endpoint and central height. -/
theorem character_eq_of_heightLaw (hL : HeightLawStatement.{i,x,y,r,u,u',w}) {N : ℕ}
    (hN : WaldspurgerGood N (ringChar k)) (hX : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (hv₀ : t.Position v₀) (hv : t.Position v) (hd : Finite (t.grade v d))
    (Dq' : f.Pair H' C' Q) (U' : Y'.At J) (v' : ToralPoint D ℚ) (b₀ : t.flat e R)
    (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G) (hv' : t.Position v')
    (hn : Y.C.CarriesBounds v v' n) (hn' : Y'.C.CarriesBounds v v' n')
    (hb : valuationHeight Y.C.G n = Y.C.eval t e b₀)
    (hb' : valuationHeight Y'.C.G n' = Y'.C.eval t e b₀) :
    Dq.character U n = Dq'.character U' n' := by
  funext h'
  exact Dq.G.faceCharacter_eq_of_heightLaw U hL (d := d) hN hX he hv₀ hv hd Dq'.G U' v' b₀
    n n' hv' hn hn' hb hb' f.r f.b Q (f.κ Q h')

end Pair
end Langlands.Endoscopy.Weighted.Facet.LeadingFan

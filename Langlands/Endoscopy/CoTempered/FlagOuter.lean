import Langlands.Endoscopy.CoTempered.FlagBlocks
import Langlands.GroupScheme.RepresentedSubgroupTransport
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.Rational.SplitComponentProof

/-! # The outer induction and its algebraic Weyl action -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
universe u v
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {b : ℕ+} {k N : ℕ} {labels : Fin N → Coordinate b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] {e : Fin k → ℝ}

local notation "χ₀" => B.scale e 0 1
local notation "Z₀" => Dynamic.centralizer (χ₀)

/-- Changing the sign of the wing weights leaves the scheme centralizer unchanged. -/
theorem wing_centralizer (B : FlagTorus a j labels ρ) (e : Fin k → ℝ) :
    Dynamic.centralizer (B.scale e 0 (-1)) = Dynamic.centralizer (B.scale e 0 1) := by
  rw [Dynamic.centralizer_eq_comap_of_mono (B.scale e 0 (-1)) ρ,
    Dynamic.centralizer_eq_comap_of_mono (B.scale e 0 1) ρ, B.diagonal_scale,
    B.diagonal_wings, GeneralLinear.centralizer_diagonalCocharacter,
    GeneralLinear.centralizer_diagonalCocharacter]
  apply congrArg (SubgroupFunctor.comap ρ)
  ext T x
  simp only [GeneralLinear.mem_blockLevi, zero_mul, zero_add, neg_one_mul, neg_neg,
    Pi.neg_apply, ne_eq, neg_inj]

namespace Frame
variable (D : Frame B) (e : Fin k → ℝ)

theorem preserves_wing : (Z₀).comap (G.innerIso D.g).hom = (Z₀) := by
  have h := Dynamic.centralizer_eq_comap_of_iso (χ₀) (G.innerIso D.g)
  rw [D.scale_action, B.wing_centralizer] at h
  exact h.symm

end Frame

/-- Any algebraic model of the same wing flag can be used, including a
Levi already given in product coordinates. -/
abbrev Wing (B : FlagTorus a j labels ρ) (e : Fin k → ℝ) :=
  Dynamic.RationalParabolicModel (B.scale e 0 1)

namespace Wing
variable (W : Wing B e) (D : Frame B)

/-- The restriction of ambient conjugation, on the entire outer Levi. -/
def action : W.M ≅ W.M :=
  W.centralizer_rep.isoOfComap W.centralizer_rep (G.innerIso D.g) (D.preserves_wing (e := e))

theorem action_comp : (action W D).hom ≫ W.m ≫ W.p = (W.m ≫ W.p) ≫ (G.innerIso D.g).hom :=
  W.centralizer_rep.isoOfComap_hom_comp W.centralizer_rep (G.innerIso D.g) (D.preserves_wing (e := e))

def component : CommGroupScheme (Spec (CommRingCat.of F)) :=
  (splitComponentStatement F W.M W.levi.isConnectedReductive).1.choose

def inclusion : (component W).toGrp ⟶ W.M :=
  (splitComponentStatement F W.M W.levi.isConnectedReductive).1.choose_spec.choose

def presentation [IsAffineHom G.X.hom] (hG : IsConnectedReductive G) :
    ParabolicRootPresentation W.p W.m (inclusion W) :=
  Classical.choice (parabolicRootPresentationExistence F G hG W.P W.M (component W)
    W.p W.m (inclusion W) W.parabolic W.levi
    (splitComponentStatement F W.M W.levi.isConnectedReductive).1.choose_spec.choose_spec)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [Smooth G.X.hom] (hG : IsConnectedReductive G)

local instance affine : IsAffine W.M.X.left := by
  have := W.levi.isConnectedReductive.isAffineHom
  exact isAffine_of_isAffineHom W.M.X.hom

variable (δ : rationalCharacters W.M) (π : SmoothRep.{0,u,v} ℂ (rationalPoints W.M))
  (C : FlagCompact G)

/-- A single moving rational character with no residual exponents. -/
def node : FlagSeries.{u,v} G 1 0 where
  P := W.P
  M := W.M
  A := component W
  p := W.p
  l := W.m
  a := inclusion W
  r := presentation W hG
  δ _ := δ
  π := SmoothRep.pullback (parabolicLeviPointHomeomorph (presentation W hG)).symm π

local notation "X₀" => node W hG δ π

def series : Series.{u,v,0} ℂ C.K :=
  ((X₀).series C).onLine (fun i : Fin 0 => i.elim0)

local notation "I₀" => series W hG δ π C

def lift : Lift (I₀).D (I₀).D :=
  (X₀).lift (X₀) C D.g (action W D) (action_comp W D)

omit [Mono ρ.hom.hom] in
theorem flag : (I₀).D.P = (Dynamic.parabolic (χ₀)).rationalPoints :=
  congrArg SubgroupFunctor.rationalPoints W.parabolic_rep.2

omit [Mono ρ.hom.hom] in
theorem levi_eq : (I₀).D.M = (Z₀).rationalPoints :=
  congrArg SubgroupFunctor.rationalPoints W.centralizer_rep.2

omit [Mono ρ.hom.hom] in
theorem radical : (I₀).D.N = (Dynamic.unipotent (χ₀)).rationalPoints :=
  congrArg SubgroupFunctor.rationalPoints
    (Dynamic.range_comp_radical_eq_unipotent_of_reductive_centralizer (χ₀) W.parabolic_rep
      W.centralizer_rep W.levi.isConnectedReductive
      (presentation W hG).leviSubgroup_isGeometricUnipotentRadical_radicalHom)

omit [Mono ρ.hom.hom] in
theorem twist (s : ℂ) (m : (I₀).D.M) :
    (((I₀).χ s).val m : ℂ) = Complex.exp
      (-(s * ((rationalCharacterValuation W.M
        ((parabolicLeviPointHomeomorph (presentation W hG)).symm m)).toAdd δ : ℂ)) *
      (Real.log (LocalField.residueCardinality F) : ℂ)) := by
  have h := FlagCompact.series_twist (presentation W hG) C (X₀).δ (X₀).π
    (exponents 1 (fun i : Fin 0 => i.elim0) s) m
  let : Unique (Fin (1 : ℕ+).val) := inferInstanceAs (Unique (Fin 1))
  have hx : exponents 1 (fun i : Fin 0 => i.elim0) s (Sum.inl default) = s := by
    simp [exponents]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_empty, add_zero, hx] at h
  exact h

omit [Mono ρ.hom.hom] in
theorem untwisted : (I₀).χ 0 = 1 := by
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro m
  apply Units.ext
  rw [twist]
  simp

theorem lift_coordinates (m : (I₀).D.M) :
    (parabolicLeviPointHomeomorph (presentation W hG)).symm ((lift W D hG δ π C).levi.symm m) =
      rationalPoints.map (action W D).inv ((parabolicLeviPointHomeomorph (presentation W hG)).symm m) :=
  FlagSeries.lift_symm (X₀) (X₀) C D.g (action W D) (action_comp W D) m

end Wing
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus

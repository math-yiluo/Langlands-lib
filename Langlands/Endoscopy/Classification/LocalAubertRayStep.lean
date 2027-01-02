import Langlands.Endoscopy.Classification.LocalAubertLeviModel
import Langlands.Endoscopy.Classification.LocalAubertPinnedRay

/-! # Principal geometry from the individual invariant cuts -/

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open TwistedAubert GeneralLinear PrincipalCuts SimultaneousTransfer Langlands.GroupScheme
open CoTempered Langlands.LocalFactor CommonClosure
open scoped PointInstances Classical PadicField.CanonicalLocalField
universe u v w i g r o a b d k m n

namespace PrincipalCuts

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H M K : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    [IsAffine K.X.left] [LocallyOfFiniteType K.X.hom]
    {α : G ≅ G} {β : M ≅ M} {N : NormData α (Iso.refl H)}
    {L : LeviCoordinates α β} {Q : LeviCoordinates (Iso.refl H) (Iso.refl K)}
    {U : LocalGroup.{g}} {V : LocalGroup.{r}} {θ : MulAut U.X}
    {I : LocalGroup.{m}} {τ : MulAut I.X} {J : LocalGroup.{n}}
    {i : OrbitModel I τ β} {j : OrbitModel J 1 (Iso.refl K)}
    {z : Fˣ →ₜ* Subgroup.center I.X} {w : Fˣ →ₜ* Subgroup.center J.X}

/-- Alignment of the center homomorphisms with a Levi norm torus. All data
here are independent of the exponent of the translating element. -/
structure RayAlignment (N : NormData α (Iso.refl H)) (L : LeviCoordinates α β)
    (Q : LeviCoordinates (Iso.refl H) (Iso.refl K)) (i : OrbitModel I τ β)
    (j : OrbitModel J 1 (Iso.refl K)) (z : Fˣ →ₜ* Subgroup.center I.X)
    (w : Fˣ →ₜ* Subgroup.center J.X) where
  levi : NormData β (Iso.refl K)
  forward : LeviMatching.Forward L Q N levi
  matched : ∀ a, ∃ s,
    levi.chart.sourceT s = baseChangeBasePoint (toAlgebraicClosure F) M (i.e (z a).val) ∧
    levi.chart.targetT (levi.chart.ξPoints s) =
      baseChangeBasePoint (toAlgebraicClosure F) K (j.e (w a).val)
  cochar : ∃ χ, L.Defines χ ∧ ∀ a,
    L.geometricGroupMap (baseChangeBasePoint (toAlgebraicClosure F) M (i.e (z a).val)) =
      rationalPoints.map (Dynamic.baseChangeCocharacter (toAlgebraicClosure F) χ)
        ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of (AlgebraicClosure F))))).symm
          (Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom a))

namespace RayAlignment
variable (T : RayAlignment N L Q i j z w)
    {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {D : Descent U θ I τ} {D' : Descent V 1 J 1}
    [SecondCountableTopology U.X] [SecondCountableTopology V.X]
    {C : OrbitChart (Rational.group P.dg) U (rationalPoints.mapEquiv α) θ}
    {B : OrbitChart (Rational.group S.dg) V 1 1}
    {R : Rational.MatchingData N P S} {A : CentralParameter F}
    {X : Set (rationalPoints (geometricGroup M))} {Y : Set (rationalPoints (geometricGroup K))}

/-- A chamber implication on the Levi torus. -/
def Compares (X : Set (rationalPoints (geometricGroup M)))
    (Y : Set (rationalPoints (geometricGroup K))) : Prop :=
  ∀ s, T.levi.chart.targetT (T.levi.chart.ξPoints s) * T.levi.chart.e' ∈ Y →
    T.levi.chart.sourceT s * T.levi.chart.e ∈ X

theorem centralRay (motion : MeasuredMotionStatement.{u,g,r,m,n})
    (line : NormLineStatement.{u}) (t : Fˣ) (k : ℕ)
    (full : FullMeasures P) (torus : S.TorusMeasures) (gal : N.GaloisStable)
    (hi : LeviModel L D C.sourceModel i) (hj : LeviModel Q D' B.targetModel j)
    (hx : L.GeometricChamber X) (hy : Q.GeometricChamber Y) (compare : T.Compares X Y)
    (factor : A.OnChambers R C B D D' (i.chamber X) (j.chamber Y) z w) :
    CentralRay R C B D D' (i.chamber X) (j.chamber Y) (z t) (w t) (A.value t) k :=
  CentralRay.ofLeviModels motion line t k full torus hi hj hx hy T.levi R.ordinary.project
    gal T.forward compare T.matched T.cochar factor

end RayAlignment

/-- Every standard label is hit by its own cut and orientation. In a merged
flag the middle cut is already absent and only the first orientation remains. -/
theorem project_standard {Λ : Type u} {R : Index Λ} {q : Label R} (hq : q ∈ standard R) :
    reflect q.1 = q.1 ∧ q.2 ∈ weyl R q.1 ∧ project R q.1 q.2 = q := by
  obtain ⟨hs,hb,hm⟩ := (Finset.mem_filter.mp hq).2
  refine ⟨hs,hb,?_⟩
  by_cases h : merged R q.1
  · have h0 : ¬ middle q.1 := fun hh => hm ⟨h,hh⟩
    have he : q.2 = false := by simpa [weyl, h0] using hb
    have hf : q.1.filter (fun j => j ≠ roots R.degree j) = q.1 :=
      Finset.filter_true_of_mem fun j hj he => h0 ⟨j,hj,he⟩
    rw [project, ite_eq_left h, hf, ← he]
  · rw [project, ite_eq_right h]

end PrincipalCuts

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x}

namespace GLComparison.PrincipalData
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    {F : Type k} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {L : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable L}
    {N : NormData α (Iso.refl T)} (A : Y.PrincipalData) (M : Rational.MatchingData N P S)
    (C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist)
    (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)
    [SecondCountableTopology (D.gl x).glGroup.X] [SecondCountableTopology (connected (B.group x)).X]

/-- One invariant cut with its actual ordinary Levi realizations and a
central translation for each relevant orientation at every positive power. -/
def RayStep (s : Cuts x.G.degree) (hs : reflect s = s) : Prop :=
  let Q := fun q : ↥(weyl x.G s) => A.ordinary (project x.G s q.val)
  let R := (A.cut s hs).data
  let V := fun q : ↥(weyl x.G s) => (A.descent (project x.G s q.val)).data
  (∀ q, (Q q).levi.ReductivePoints F) ∧
  ∃ (a : Subgroup.center (A.cut s hs).M.X) (w : ∀ q, Subgroup.center (Q q).levi.X)
    (X : ℕ → Set (A.cut s hs).M.X) (Z : ∀ q, ℕ → Set (Q q).levi.X)
    (χ : ↥(weyl x.G s) → ℂˣ),
    (A.cut s hs).MatrixRay C.sourceModel a X ∧
    (∀ q, Ordinary.MatrixRay.{g,r,b,k} (A.descent (project x.G s q.val)) J.targetModel (w q) (Z q)) ∧
    ∀ l : ℕ, 0 < l →
      PinnedChambers N C.sourceModel J.targetModel (R.chart.i '' X l)
        (fun q => (V q).chart.i '' (Z q l)) ∧
      ∀ q, CentralRay M C J R (V q) (X l) (Z q l) a (w q) (χ q) l

variable {A M C J}

theorem of_raySteps (h : ∀ s hs, A.RayStep M C J s hs) :
    (∀ q ∈ standard x.G, (A.ordinary q).levi.ReductivePoints F) ∧ A.MatrixRays M C J := by
  constructor
  · intro q hq
    obtain ⟨hs,hb,he⟩ := project_standard hq
    have hred := (h q.1 hs).1 ⟨q.2,hb⟩
    dsimp only at hred
    rw [he] at hred
    exact hred
  · intro s hs
    obtain ⟨a,w,X,Z,χ,ht,ho,hg⟩ := (h s hs).2
    let c := fun b => if hb : b ∈ weyl x.G s then χ ⟨b,hb⟩ else 1
    refine ⟨a,w,X,Z,c,ht,ho,?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with l hl
    refine ⟨(hg l hl).1,fun q => ?_⟩
    simp only [c, dite_eq_left q.property]
    exact (hg l hl).2 q

end GLComparison.PrincipalData

namespace ParameterCharts.Pinned
variable {P : StarPlace.{b,u} W} {M : StarFieldModels P B}
    {C : ParameterCharts.{u,v,w,i,g,r,o,a,b,d,k} D z M} {β : ℂ}
    (J : C.Pinned β) (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))

private local instance : CharZero P.F.Carrier :=
  Algebra.charZero_of_charZero (Padic P.p) P.F.Carrier

/-- Use the one ordered cut at zero to specify every ordinary Levi. -/
def Steps : Prop :=
  letI := C.ga; letI := C.gt; letI := C.gh
  letI := C.ta; letI := C.tt; letI := C.th
  letI := C.oldGL; letI := C.oldGroup; letI := C.newGL; letI := C.newGroup
  let M₀ := C.matching
  let R := Rational.MatchingData.ofFactors M₀.factors M₀.compatible M₀.trivial M₀.ordinary
  let rows := D.rationalRows x R C.charts.C' C.charts.J'
  ∀ s hs, (J.X.Y.sharedRowsOver P.F.Carrier Z e J.cuts rows).data.RayStep R C.charts.C' C.charts.J' s hs

set_option maxHeartbeats 2300000 in
/-- All reductivity and matrix ray inputs can be read off per cut. -/
theorem geometry_of_steps (h : J.Steps Z e) : J.X.Y.PrincipalGeometry P.F.Carrier Z e := by
  let := C.ga; let := C.gt; let := C.gh
  let := C.ta; let := C.tt; let := C.th
  let := C.oldGL; let := C.oldGroup; let := C.newGL; let := C.newGroup
  unfold Steps at h
  dsimp only at h
  obtain ⟨levi,rays⟩ := GLComparison.PrincipalData.of_raySteps h
  exact J.geometry Z e levi rays

end ParameterCharts.Pinned
end PacketTable
end Langlands.Endoscopy.Classification

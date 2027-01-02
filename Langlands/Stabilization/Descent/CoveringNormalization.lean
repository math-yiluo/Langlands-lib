import Langlands.Stabilization.Descent.CoveringComponents
import Langlands.Stabilization.Descent.CoveringBranches
import Langlands.Stabilization.Descent.DescentComparison
import Langlands.Stabilization.Descent.DescentGerm

/-! # Local representatives and the normalized row of MW VII.5.9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global StableParameters DescentMarking DescentRefinement
open Nonstandard Nonstandard.Local Endoscopy.SimultaneousTransfer
open CoveringComponents CoveringComponents.Neutral DescentIndividual DescentIndividual.Product
open scoped Classical Nonstandard.Local

universe u v w z s

namespace CoveringNormalization

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {E : Expansion.{u} F V} {L : E.Torus} {p : Pair E.C}
  (B : DescentComparison.Data.{u,v,w,z} L p)

/-- Local transfer germs for the specified occurrence and all transporters
in the relevant double classes. The factors may depend on the occurrence. -/
structure Constants where
  germ : ∀ h, L.J p B.Y B.π h → ∀ (a : V) (y : Rep B.P a),
    label B.P a y ∈ B.Y.A h a.val → DescentGerm.{0}
  comparison : ∀ h t a y e, ∃ δ, (germ h t a y e).Law δ

variable (hc : CoveringComponentsStatement) {B} (S : Section B.P V) (C : Neutral B.P V) (K : Constants B)
  {h : B.Y.H} (t : L.J p B.Y B.π h)

def Constants.atRep (a : V) (d : Relevant B.Y h a) :=
  K.germ h t a (S.rep a d.val) ((S.right a d.val).symm ▸ d.property)

def Constants.delta (a : V) (d : Relevant B.Y h a) : ℂˣ :=
  (K.comparison h t a (S.rep a d.val) ((S.right a d.val).symm ▸ d.property)).choose

/-- Assign all coefficients and all constants at once, before imposing
either family's comparison laws. -/
def family : DescentAssembly.Family.{v,w} B.P V B.R :=
  { B.Y with
    c := C.coefficient S
    row := fun h x => { B.Y.row h x with
      δ := fun j => ∏ a, K.delta S ((B.rows h x).symm j) a (entry x a) } }

/-- Change the two numerical fields only. In particular `π`, `rows`, the
rational fibre, the auxiliary tests and the original cover are retained. -/
def data : DescentComparison.Data.{u,v,w,z} L p where
  P := B.P
  R := B.R
  Y := family S C K
  Z := { C := B.Z.C, p := B.Z.p, chambers := B.Z.chambers, normalized := B.Z.normalized,
         base := B.Z.base, params := B.Z.params, point := B.Z.point, one := B.Z.one,
         f := B.Z.f, sc := B.Z.sc, pull := B.Z.pull }
  coord := B.coord
  pair := B.pair
  chambers := B.chambers
  π := B.π
  rows := B.rows
  classes := { fibre := B.classes.fibre, label := B.classes.label,
               chart := B.classes.chart, i := B.classes.i }

variable {P Q : Pins V} {D : Nonstandard.Comparison P Q}

instance normalConnected {P : DescentPlaces F} (C : Neutral P V) {a : V} (y : Rep P a) :
    (C.connected y).Normal := by
  let := C.normal a
  unfold connected
  infer_instance

abbrev component (a : V) (d : Relevant B.Y h a) :=
  stable (S.rep a d.val) ⧸ C.connected (S.rep a d.val)

/-- The branch representatives as a subset of the local transporter space. -/
abbrev chosen (h : B.Y.H) (a : V) :=
  Set.range fun d : Relevant B.Y h a => S.rep a d.val

def representatives (h : B.Y.H) (a : V) : Relevant B.Y h a ≃ ↥(chosen S h a) :=
  Equiv.ofInjective (fun d : Relevant B.Y h a => S.rep a d.val) (by
    intro d d' e
    apply Subtype.ext
    exact (S.right a d.val).symm.trans ((congrArg (label B.P a) e).trans (S.right a d'.val)))

/-- The two local descents and the individual transfers. The labels are
actual relevant classes and the acting group is the rational component group. -/
structure LocalData (h : B.Y.H) (G : Germs D) where
  finite : ∀ a, Fintype (Relevant B.Y h a)
  base : ∀ a, Relevant B.Y h a
  aux : V → Tests.{0,0}
  act : ∀ a, component S C a (base a) →* Module.End ℂ ((D.data a).InvariantGerm (G.p a) (G.q a))
  descend : ∀ a, (aux a).Q →ₗ[ℂ] (D.data a).InvariantGerm (G.p a) (G.q a)
  fixed : ∀ a x, (∀ γ, act a γ x = x) → x ∈ LinearMap.range (descend a)
  transfer : ∀ a, ↥(chosen S h a) → (aux a).Q →ₗ[ℂ] G.space a
  identity : ∀ a u f, descend a u = ((D.data a).rationalKernel (G.p a) (G.q a)).mkQ f →
    transfer a (representatives S h a (base a)) u = ((D.data a).stableKernel (G.p a) (G.q a)).mkQ f
  first : ∀ a, (aux a).Q → ↥(tests (P a))
  second : ∀ a, (aux a).Q → ↥(tests (Q a))

variable {S C} {G : Germs D}

namespace LocalData

variable (X : LocalData S C h G)

def localBranches (a : V) : (D.data a).Branches (G.p a) (G.q a) where
  aux := X.aux a
  Y := Relevant B.Y h a
  finite := X.finite a
  base := X.base a
  Γ := component S C a (X.base a)
  act := X.act a
  descend := X.descend a
  fixed := X.fixed a
  transfer := fun d => X.transfer a (representatives S h a d)
  identity := X.identity a

/-- Use the index of the tuple subgroup itself. -/
def branches : G.BranchSum where
  R := X.localBranches
  degree := fun y => C.degree (fun a => S.rep a (y a).val)
  positive := by
    intro y
    rw [(hc C).2.2.2.1]
    exact Finset.prod_pos (fun a _ => (hc C).2.1 a _)
  base_degree := (hc C).2.2.2.1 _
  delta := K.delta S t

def factors : (X.branches hc K t).Factors where
  index := fun a d => C.localIndex (S.rep a d.val)
  degree := fun _ => (hc C).2.2.2.1 _
  first := X.first
  second := X.second

def classes (a : V) : Relevant (data S C K).Y h a ≃ ((X.branches hc K t).R a).Y :=
  Equiv.refl _

end LocalData

variable {M : Presentations.{s}} {r : M.Row V}

/-- Choice of pullback and finite expansion, independently of normalization. -/
structure ExpansionData (X : LocalData S C h G) (U : CoveringChart.Coordinates r) where
  pull : (B.Y.o h).group.stable.Q →ₗ[ℂ] r.model.U.input.stable.Q
  J : Type
  [termsFinite : Fintype J]
  coeff : J → ℂ
  aux : J → ∀ a, (X.aux a).Q
  source : J → r.model.U.input.stable.Q
  target : J → B.Y.Profiles h → r.model.U.input.stable.Q

variable {U : CoveringChart.Coordinates r} {X : LocalData S C h U.germs}

def ExpansionData.terms (W : ExpansionData X U) : CoveringBranches.Terms U (data S C K).Y h where
  pull := W.pull
  branches := X.branches hc K t
  factors := X.factors hc K t
  classes := X.classes hc K t
  J := W.J
  terms := W.termsFinite
  coeff := W.coeff
  aux := W.aux
  source := W.source
  target := W.target

end CoveringNormalization

open CoveringNormalization

/-- Identify the representatives and local transfer constants, compute both
products for arbitrary presentations and normalize the selected covering row. -/
def CoveringNormalizationStatement : Prop :=
  ∀ (hc : CoveringComponentsStatement) {F : Type} [Field F] [NumberField F]
    {V : Finset (Place F)} {E : Expansion.{u} F V} {L : E.Torus} {p : Pair E.C}
    {B : DescentComparison.Data.{u,v,w,z} L p} {S : Section B.P V} {C : Neutral B.P V}
    {K : Constants B} {h : B.Y.H},
    (∀ (t : L.J p B.Y B.π h) (a : V),
      chosen S h a = S.rep a '' (B.Y.A h a.val) ∧
      ∀ d : Relevant B.Y h a, label B.P a (representatives S h a d).val = d.val ∧
        (K.atRep S t a d).Law (K.delta S t a d)) ∧
    (∀ (t : L.J p B.Y B.π h) {P Q : Pins V} {D : Nonstandard.Comparison P Q}
      {G : Germs D} (X : LocalData S C h G) (x : B.Y.Profiles h),
      let B' := data S C K
      let A := X.branches hc K t
      let T := X.factors hc K t
      let y : A.Index := fun a => X.classes hc K t a (entry x a)
      B'.Y.c x.val = (A.degree y : ℝ)⁻¹ ∧
      (B'.Y.c x.val : ℂ) = ∏ a, (T.index a (y a) : ℂ)⁻¹ ∧
      (B'.Y.row h x).δ (B'.rows h x t) = ∏ a, A.delta a (y a)) ∧
    ∀ (t : L.J p B.Y B.π h) {M : Presentations.{s}} {r : M.Row V}
      (U : CoveringChart.Coordinates r) (X : LocalData S C h U.germs) (W : ExpansionData X U),
      (W.terms hc K t).Normalization (fun x => (data S C K).rows h x t)

end Langlands.Stabilization.Descent

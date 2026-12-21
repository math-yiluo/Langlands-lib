import Langlands.Endoscopy.Tempered.LocalizedWeakStatement
import Langlands.Endoscopy.Tempered.LeviResolutionStatement
import Langlands.Endoscopy.Tempered.ConnectedLeviDescentStatement
import Langlands.Endoscopy.GenericIntertwining.WeylStepIntegral
import Langlands.Endoscopy.GenericIntertwining.LocalCoefficient
import Langlands.Representation.Smooth.Contragredient.Definitions

/-! # Finite local inputs for detection on the weak comparison table -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Induction Whittaker GenericIntertwining
open ConnectedLevi LeviSections MeasureTheory Filter
open scoped Classical _root_.Topology

universe u v w i g r o a j l t

namespace FiniteLocal

section Integral
variable {G M : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] (A : ParabolicModel G M) (H : OpenSubgroup G)
    (w : A.Lift)

abbrev radical := A.project.ker.map A.P.subtype
abbrev domain := WeylQuotient (radical A) (radical A) w.rep

/-- Common coordinates for the Weyl integral and one flat parameter line. -/
structure Line where
  lift : w.rep ∈ H
  inside : radical A ≤ H.toSubgroup
  [meas : MeasurableSpace (domain A w)]
  μ : Measure (domain A w)
  K : OpenSubgroup G
  compact : IsCompact (K : Set G)
  iwasawa : ∀ x : G, ∃ p : A.P, ∃ k : K, x = (p : G) * k
  weight : M → ℂ
  add : ∀ m n, weight (m * n) = weight m + weight n
  height : G → ℂ
  flat : ∀ (p : A.P) (k : K), height ((p : G) * k) = weight (A.project p)
  region : Set ℂ
  connected : IsPreconnected region
  zero : 0 ∈ region
  s : ℂ
  convergence : s ∈ region
  factor : ℂ → ℂ
  nonzero : ∀ᶠ z in 𝓝[≠] s, factor z ≠ 0

variable {A H w}

/-- The scalar value at zero of the normalized integral of a flat section. -/
def Formula (D : Line A H w) (f : G → ℂ) (x : G) (a : ℂ) : Prop :=
  let _ := D.meas
  ∃ α : ℂ → ℂ, MeromorphicOn α D.region ∧ ContinuousAt α 0 ∧ α 0 = a ∧
    ∀ᶠ z in 𝓝[≠] D.s, ∃ F : domain A w → ℂ,
      (∀ n : radical A, F (Quotient.mk _ n) =
        let y := w.rep⁻¹ * n * x
        Complex.exp (z * D.height y) * f y) ∧
      Integrable F D.μ ∧ (∫ q, F q ∂D.μ) = D.factor z * α z

/-- Ambient coordinates for a scalar test on the identity component. -/
def onH (H : OpenSubgroup G) (f : H → ℂ) (x : G) : ℂ :=
  if h : x ∈ H then f ⟨x,h⟩ else 0

variable {V : Type r} [AddCommGroup V] [Module ℂ V]

/-- A defining integral for the unpaired map in the table. -/
def Ambient (D : Line A H w) {π : Representation ℂ M V} (O : ParabolicModel.Operator π w)
    {L : Type g} [Group L] [TopologicalSpace L] (ρ : Representation ℂ L V) : Prop :=
  ∀ (f : SmoothFunctions A.P (inducing A π)) (x : G) (ℓ : SmoothDual ρ),
    Formula D (fun y => ℓ.val (eval _ _ f y)) x (ℓ.val (eval _ _ (O.normalized f) x))

/-- The corresponding defining integral on the connected group alone. -/
def Connected (D : Line A H w) {σ τ : Representation ℂ (Q A H) V}
    (T : (smoothInduced (Q A H) σ).IntertwiningMap (smoothInduced (Q A H) τ))
    {L : Type g} [Group L] [TopologicalSpace L] (ρ : Representation ℂ L V) : Prop :=
  ∀ (f : SmoothFunctions (Q A H) σ) (x : H) (ℓ : SmoothDual ρ),
    Formula D (onH H (fun y => ℓ.val (eval _ _ f y))) x (ℓ.val (eval _ _ (T f) x))

end Integral

/-- Earlier inverse Weyl composition on the normalized maps at zero. -/
def InverseLaw {G : Type g} [Group G] {V Z : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z] {ρ : Representation ℂ G V} {τ : Representation ℂ G Z}
    (T : ρ.IntertwiningMap τ) : Prop :=
  ∃ S : τ.IntertwiningMap ρ, (∀ x, S (T x) = x) ∧ ∀ y, T (S y) = y

/-- Bruhat geometry and genericity only on the inducing packet. -/
structure GenericData {G M : Type g} [Group G] [TopologicalSpace G] [Group M]
    (P : Subgroup G) (q : P →* M) (δ : SmoothCharacter ℂ P) {J : Type j} {V : J → Type r}
    [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)] (π : ∀ d, Representation ℂ M (V d)) where
  U : Subgroup G
  χ : U →* ℂˣ
  Uₘ : Subgroup M
  χₘ : Uₘ →* ℂˣ
  closed : IsClosed (P : Set G)
  unip : IsClosed (U : Set G)
  compact : ∃ C : Set G, IsCompact C ∧ ∀ x : G, ∃ p : P, ∃ y ∈ C, (p : G) * y = x
  limit : Jacquet.Localization.IsLimitOfCompactSubgroups U
  kernel : IsOpen (χ.ker : Set U)
  cells : HeredityGeometry P U q δ χ Uₘ χₘ
  smooth : ∀ d, IsSmooth ((π d).comp q)
  generic : ∃! d, Nontrivial (functionals Uₘ χₘ (π d))
  one : ∀ d, Nontrivial (functionals Uₘ χₘ (π d)) → Module.finrank ℂ (functionals Uₘ χₘ (π d)) = 1

section Table
variable (P : TablePlace.{u,v,w,i,g,r,o,a})

abbrev model := P.R.model P.p
abbrev identity := (P.B.group P.x).identity
abbrev lift := P.R.lift P.p P.z.toWeyl
abbrev intersection := Q (model P) (identity P)
abbrev embed := P.H.subtype.subgroupComap P.parabolic
abbrev project := (model P).project.comp (embed P)

def half : SmoothCharacter ℂ (intersection P) where
  toMonoidHom := (model P).half.toMonoidHom.comp (embed P)
  isOpen_ker := (model P).half.isOpen_ker.preimage
    (show Continuous (embed P) from (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

/-- The connected Levi in the chart meeting every parabolic coset. -/
structure Chart where
  cover : ∀ x : (P.B.group P.x).X, ∃ p : P.parabolic, ∃ h : P.H, x = (p : _) * (h : (P.B.group P.x).X)
  L : OpenSubgroup (P.R.linear.Levi P.p)
  [normal : L.toSubgroup.Normal]
  [index : L.toSubgroup.FiniteIndex]
  components : (∀ x, x ∈ L) ∨ ∃ (χ : P.R.linear.Levi P.p →* ℂˣ) (ε : P.R.linear.Levi P.p),
    ε ∉ L ∧ ε ^ 2 = 1 ∧ ∀ x, (χ x : ℂ) = if x ∈ L then 1 else -1
  image : ∀ x, project P x ∈ L
  liftInside : ∀ x : L, ((model P).lift x : (P.B.group P.x).X) ∈ P.H
  J : Type j
  [fin : Fintype J]
  C : CharacterFamily.{g,j,r} L J
  W : L ≃* L
  packet : PacketRestriction L P.inducingAt C
  twists : PairedTwists L P.inducingAt C (lift P).act.toMulEquiv W (fun b => (P.pairedAt b).extension)

attribute [instance] Chart.normal Chart.index Chart.fin

variable {P} (E : Chart.{u,v,w,i,g,r,o,a,j} P)

def Chart.q : intersection P →* E.L :=
  (project P).codRestrict E.L.toSubgroup E.image

abbrev Chart.σ (d : E.J) := twist (half P).toMonoidHom ((E.C.rep d).comp E.q)
abbrev Chart.τ (d : E.J) := twist (half P).toMonoidHom
  (((E.C.rep d).comp E.W.symm.toMonoidHom).comp E.q)
abbrev Chart.Y (d : E.J) := smoothInduced (intersection P) (E.σ d)

variable (P)

set_option maxHeartbeats 1200000 in
/-- Ordinary and even orthogonal parabolics with `G = P H`. -/
structure Cover where
  E : Chart.{u,v,w,i,g,r,o,a,j} P
  ε : (P.B.group P.x).X
  conj : ∀ h : P.H, (h : (P.B.group P.x).X) * ε = ε * (P.c h : (P.B.group P.x).X)
  preserves : MeasurePreserving P.c P.haar P.haar
  D : Line (model P) (identity P) (lift P)
  full : ∀ b, Ambient D (P.pairedAt b) (res E.L P.inducingAt b)
  T : ∀ d, (E.Y d).IntertwiningMap (smoothInduced (intersection P) (E.τ d))
  integral : ∀ d, Connected D (T d) (E.C.rep d)
  generic : GenericData (intersection P) E.q (half P) E.C.rep
  fixed : ∀ d, Nontrivial (functionals generic.Uₘ generic.χₘ (E.C.rep d)) →
    Nonempty (Representation.Equiv ((E.C.rep d).comp E.W.symm.toMonoidHom) (E.C.rep d))
  inverse : ∀ d, InverseLaw (T d)
  adm : ∀ d : FixedClass E.C E.W, IsAdmissible (E.Y d.val)
  split : ∀ d : FixedClass E.C E.W, Splitting.{g,max g r,l,t} (E.Y d.val)

abbrev translatedFiber (b : P.residualOcc) :=
  twist (half P).toMonoidHom
    (((P.inducingAt b).comp (lift P).act.symm.toMonoidHom).comp (project P))

/-- The even orthogonal parabolic contained in the identity component. -/
structure Inside where
  even : P.B.C.kind (P.B.P P.x).group = .evenO
  inside : P.parabolic ≤ P.H
  ε : (P.B.group P.x).X
  outside : ε ∉ P.H
  square : ε * ε = 1
  cover : ∀ x : (P.B.group P.x).X, x ∈ P.H ∨ ∃ h : P.H, x = ε * h
  conj : ∀ h : P.H, (h : (P.B.group P.x).X) * ε = ε * (P.c h : (P.B.group P.x).X)
  preserves : MeasurePreserving P.c P.haar P.haar
  D : Line (model P) (identity P) (lift P)
  full : ∀ b, Ambient D (P.pairedAt b) (P.inducingAt b)
  smooth : ∀ b, IsSmooth (P.inducingAt b)
  T : ∀ b, (P.piece b).IntertwiningMap (smoothInduced (intersection P) (translatedFiber P b))
  integral : ∀ b, Connected D (T b) (P.inducingAt b)
  generic : GenericData (intersection P) (project P) (half P) P.inducingAt
  d : generic.U ≃* generic.U
  stable : ∀ u : generic.U, P.c u = (d u : P.H)
  fixes : ∀ u : generic.U, generic.χ (d u) = generic.χ u
  inverse : ∀ b, InverseLaw (P.pairedAt b).normalized
  adm : ∀ b, IsAdmissible (P.piece b)
  split : ∀ b, Splitting.{g,max g r,l,t} (P.piece b)

end Table
end FiniteLocal

open FiniteLocal

/-- Local detection at a proper tempered presentation, in either geometry. -/
def FiniteLocalDetectionStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup P.H] [LocallyCompactSpace P.H],
    P.B.Presents P.x → P.x.G.Tempered P.x.ψ → P.p.component P.z ∈ (P.B.P P.x).family.plus →
    P.p.residual.G.degree < P.x.G.degree → P.B.Presents P.p.residual →
    P.p.residual.G.Tempered P.p.residual.ψ → P.B.TemperedMembers P.p.residual →
    (∀ b, (P.R.linear.group (P.B.C.dim (P.p.gl b))).Tempered (P.R.linear.rep (P.p.gl b))) →
    (∀ K : OpenSubgroup (P.R.linear.Levi P.p), ∃ L : OpenSubgroup (P.R.linear.Levi P.p),
      IsCompact (L : Set (P.R.linear.Levi P.p)) ∧ L ≤ K) →
    (Nonempty (Cover.{u,v,w,i,g,r,o,a,j,l,t} P) ∨ Nonempty (Inside.{u,v,w,i,g,r,o,a,l,t} P)) →
    P.LocalDetection.{u,v,w,i,g,r,o,a,j,max g r,0,l,t}

end Langlands.Endoscopy.Tempered

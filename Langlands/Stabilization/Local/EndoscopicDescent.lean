import Langlands.Stabilization.Local.EndoscopicTheta
import Langlands.Stabilization.Local.StableDescent

/-! # Endoscopic descent to a relevant Levi, MW VIII.3.3 (i) -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.EndoscopicFamily
open Endoscopy.SimultaneousTransfer CompactSystem StableSystem

universe u v w r t k l p z m n h j

/-- The two factorizations of the centre map in II.1.14 (4)–(6). -/
structure CentreSquare where
  X : Type n
  Y : Type n
  Z : Type n
  T : Type n
  [gx : Group X]
  [gy : Group Y]
  [gz : Group Z]
  [gt : Group T]
  f : X →* Y
  g : Y →* T
  p₂ : X →* Z
  q : Z →* T
  onto_f : Function.Surjective f
  onto_p₂ : Function.Surjective p₂
  comm : g.comp f = q.comp p₂

attribute [instance] CentreSquare.gx CentreSquare.gy CentreSquare.gz CentreSquare.gt

/-- The indices and multiplicity read from the four maps of the square. -/
def CentreSquare.Realizes (D : CentreSquare.{n}) (i e d j : ℂ) (m : ℕ) : Prop :=
  i = (Nat.card D.f.ker : ℂ)⁻¹ ∧ e = d * (Nat.card D.g.ker : ℂ)⁻¹ ∧
    j = (Nat.card D.q.ker : ℂ)⁻¹ ∧ m = Nat.card D.p₂.ker

variable {ι : Type w} {A B : ι → Tests.{u,v}} {X : Tests.{u,v}}
    {W : Type k} [Group W] [TopologicalSpace W]
    (F : EndoscopicFamily.{u,v,w,k,l} X B W) (S : StableSystem.{u,v,w,r,k} A B W)
    {κ : Type m} [Fintype κ] {C D : κ → Tests.{u,v}} (T : StableSystem.{u,v,m,h,k} C D W)
    {J : Type j} [Fintype J] {Y : J → Tests.{u,v}} (R : ∀ L, EndoscopicFamily.{u,v,m,k,l} (Y L) D W)
    {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type n} [Group H] (P : Coordinates ι κ E H) (Q : Coordinates Unit J E H)
    (c : ∀ G K, (A G).Q →ₗ[ℂ] (C K).Q) (r : ∀ L, X.Q →ₗ[ℂ] (Y L).Q)

/-- Transfer then take a constant term, with an ordinary lift for the
subtraction at the smaller group. -/
def restricted (a : F.Param × κ) (x : X.Q) : (C a.2).Q :=
  c (F.groupAt a.1) a.2 (S.lift _ (F.transfer a.1 x))

/-- The nonzero pairs are grouped by the projected elliptic parameter.
An empty fibre is permitted at zero weight. -/
def Fibres : Prop :=
  ∃ π : F.Param × κ → Option (Σ L, (R L).Param),
    (∀ a, π a = none → F.coeff a.1 * P.e (F.groupAt a.1) a.2 = 0) ∧
    ∀ b : Σ L, (R L).Param,
      let I := univ.filter fun a => π a = some b
      (I.Nonempty ∨ Q.d () b.1 * (R b.1).coeff b.2 = 0) ∧
      ∀ a ∈ I, (∃ Z : CentreSquare.{n}, Z.Realizes (F.coeff a.1) (P.e (F.groupAt a.1) a.2)
        (Q.d () b.1) ((R b.1).coeff b.2) I.card) ∧
        ∃ h : a.2 = (R b.1).groupAt b.2, ∀ x, T.proj _ (h ▸ F.restricted S c a x) =
          (R b.1).transfer b.2 (r b.1 x)

/-- Relevant constant terms of the first endoscopic map from ordinary
descent and the matching and centre data of the two regroupings. -/
def RelevantStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {X : Tests.{u,v}}
    {W : Type k} [Group W] [TopologicalSpace W]
    (F : EndoscopicFamily.{u,v,w,k,l} X B W) (S : StableSystem.{u,v,w,r,k} A B W)
    {κ : Type m} [Fintype κ] {C D : κ → Tests.{u,v}} (T : StableSystem.{u,v,m,h,k} C D W)
    {J : Type j} [Fintype J] {Y : J → Tests.{u,v}} (R : ∀ L, EndoscopicFamily.{u,v,m,k,l} (Y L) D W)
    {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type n} [Group H] (P : Coordinates ι κ E H) (Q : Coordinates Unit J E H)
    {V : Type t} [AddCommGroup V] [Module ℂ V] {U : Type p} [AddCommGroup U] [Module ℂ U]
    (base : Row A V) (lower : Row C U) (p : V →ₗ[ℂ] U)
    (c : ∀ G K, (A G).Q →ₗ[ℂ] (C K).Q) (r : ∀ L, X.Q →ₗ[ℂ] (Y L).Q),
    P.Reindex S T c → (∀ G s K, P.left S G (some s, K) ≠ 0 → T.Descends lower K) →
    (∀ G x, p (base G x) = ∑ K, P.d G K • lower K (c G K x)) →
    F.Fibres S T R P Q c r → (∀ L s, T.Descends lower ((R L).groupAt s)) →
    ∀ x, p (F.theta S base x) = ∑ L, Q.d () L • (R L).theta T lower (r L x)

/-- Principal descent needs only the ordinary constant term equality. -/
def PrincipalDescentStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) {κ : Type m} [Fintype κ] {C D : κ → Tests.{u,v}}
    (T : StableSystem.{u,v,m,h,k} C D W)
    {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type n} [Group H] (P : Coordinates ι κ E H)
    {V : Type t} [AddCommGroup V] [Module ℂ V] {U : Type p} [AddCommGroup U] [Module ℂ U]
    (base : Row A V) (lower : Row C U) (p : V →ₗ[ℂ] U) (c : ∀ G K, (A G).Q →ₗ[ℂ] (C K).Q),
    (∀ G x, p (base G x) = ∑ K, P.d G K • lower K (c G K x)) →
    ∀ G x, p (principal S base G x) = ∑ K, P.d G K • principal T lower K (c G K x)

def EndoscopicDescentStatement : Prop :=
  RelevantStatement.{u,v,w,r,t,k,l,p,z,m,n,h,j} ∧ PrincipalDescentStatement.{u,v,w,r,t,k,p,z,m,n,h}

end Langlands.Stabilization.Local.EndoscopicFamily

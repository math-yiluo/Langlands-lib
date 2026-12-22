import Langlands.Stabilization.Local.StableTheta
import Langlands.Stabilization.Local.WeightedCharacters.CompactComparison
import Langlands.Stabilization.Local.WeightedCharacters.LeviCoefficient

/-! # Compact comparison under endoscopic transfer -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Endoscopy.SimultaneousTransfer
open Coefficient Classical Finset

universe u v w k r i

/-- An elliptic datum with finite barred centre. -/
structure Elliptic (W : Type k) [Group W] [TopologicalSpace W] where
  L : TwistedMatrixLGroup W
  a : W → ComplexGL L.n
  D : EndoscopicDatum L a
  elliptic : D.IsElliptic
  finiteOrder : barredCentreOrder D ≠ 0

variable {W : Type k} [Group W] [TopologicalSpace W]

def Elliptic.weight (D E : Elliptic W) : ℂ := (iLevi D.D E.D : ℚ)

/-- The two levels of elliptic translates in coordinates on the fixed centre
of the bottom Levi. The supports omit the non-elliptic data. -/
structure Translates (W : Type k) [Group W] [TopologicalSpace W]
    (T : Type) [CommGroup T] (Λ : Type w) where
  M : Elliptic W
  centre : T ≃* twistFixed M.L
  A : Subgroup T
  B : Λ → Subgroup T
  sub : ∀ l, A ≤ B l
  upper : Finset (T ⧸ A)
  lower : ∀ l, Finset (T ⧸ B l)
  projects : ∀ l (s : ↥upper), QuotientGroup.map A (B l) (MonoidHom.id T) (sub l) s.val ∈ lower l
  G : ↥upper → Elliptic W
  L : ∀ l, ↥(lower l) → Elliptic W

variable {T : Type} [CommGroup T] {Λ : Type w} (P : Translates W T Λ)

/-- Forget the translate modulo the larger centre. -/
def Translates.proj (l : Λ) (s : ↥P.upper) : ↥(P.lower l) :=
  ⟨QuotientGroup.map P.A (P.B l) (MonoidHom.id T) (P.sub l) s.val, P.projects l s⟩

/-- One inducing representation, height and regular contour. Ordinary and compact
invariant characters are formed before the two endoscopic subtractions. -/
structure Spectrum (W : Type k) [Group W] [TopologicalSpace W]
    (Ω : Type i) [PartialOrder Ω] [Fintype Ω] where
  A : Ω → Tests.{u,v}
  B : Ω → Tests.{u,v}
  SA : Ω → Tests.{u,v}
  SB : Ω → Tests.{u,v}
  maps : CharacterMaps A B
  compact : StableSystem.{u,v,i,r,k} A SA W
  ordinary : StableSystem.{u,v,i,r,k} B SB W
  J : ∀ g, (B g).Test →ₗ[ℂ] ℂ

variable {Ω : Type i} [PartialOrder Ω] [Fintype Ω] (R : Spectrum.{u,v,k,r,i} W Ω)

namespace Spectrum

def SI := R.ordinary.subtract (R.maps.invariant R.J)

def cSI := R.compact.subtract (R.maps.compactInvariant (fun g => (R.J g).comp (R.maps.incl g)))

end Spectrum

/-- Ordinary representatives whose stable images satisfy the transfer rows. -/
structure TransferLift (X Y Z : Tests.{u,v}) (p : Y.Q →ₗ[ℂ] Z.Q) where
  rows : Matching X Z
  lift : X.Q →ₗ[ℂ] Y.Q
  transfer : rows.IsTransfer (p.comp lift)

variable [PartialOrder Λ] [Fintype Λ] [OrderTop Λ]
    {A B : Λ → Tests.{u,v}} (D : CharacterMaps A B)

/-- The transfers at both levels, and representatives of the smaller stable
compact theta maps. Only the map at `t = P.proj l s` enters the formulas. -/
structure ComparisonMaps where
  top : ↥P.upper → Ω
  mid : ∀ l, ↥(P.lower l) → Ω
  ambient : ∀ s, TransferLift (A ⊤) (R.A (top s)) (R.SA (top s)) (R.compact.proj (top s))
  levi : ∀ l t, TransferLift (B l) (R.B (mid l t)) (R.SB (mid l t)) (R.ordinary.proj (mid l t))
  theta : ∀ l t s, (R.A (top s)).Q →ₗ[ℂ] (R.B (mid l t)).Q

namespace ComparisonMaps

variable {P R} (C : ComparisonMaps P R (A := A) (B := B))

/-- The compact and ordinary versions of X.4.4(2) and (1), respectively. -/
def compactE (f : (A ⊤).Q) := ∑ s, (P.G s).weight P.M * R.cSI (C.top s) ((C.ambient s).lift f)

def invariantE (l : Λ) (x : (B l).Q) :=
  ∑ t, (P.L l t).weight P.M * R.SI (C.mid l t) ((C.levi l t).lift x)

def input (f : (A ⊤).Q) (l : Λ) (t : ↥(P.lower l)) (s : ↥P.upper) :=
  C.theta l t s ((C.ambient s).lift f)

/-- The representative of the endoscopic compact theta in X.4.4. -/
def thetaE (f : (A ⊤).Q) (l : Λ) (t : ↥(P.lower l)) :=
  ∑ s ∈ univ.filter (P.proj l · = t), (P.G s).weight (P.L l t) • C.input f l t s

/-- X.4.3 applied in one endoscopic space. -/
def Expands (f : (A ⊤).Q) (s : ↥P.upper) : Prop :=
  R.cSI (C.top s) ((C.ambient s).lift f) =
    ∑ l, R.SI (C.mid l (P.proj l s)) (C.input f l (P.proj l s) s)

/-- Equality of compact theta with transfer in the stable quotient and
stability of the corresponding lower character. -/
def Compatible (f : (A ⊤).Q) (x : ∀ l, (B l).Q) (l : Λ) (t : ↥(P.lower l)) : Prop :=
  let a := C.mid l t
  let p := R.ordinary.proj a
  LinearMap.ker p ≤ LinearMap.ker (R.SI a) ∧
    p (C.thetaE f l t) = p ((C.levi l t).lift (x l))

/-- Subtract the proper endoscopic terms in the identity fibre of the Levi. -/
def innerTheta (f : (A ⊤).Q) (x : ∀ l, (B l).Q) (s₀ : ↥P.upper) (l : Λ) :=
  let t := P.proj l s₀
  (C.levi l t).lift (x l) - ∑ s ∈ (univ.erase s₀).filter (P.proj l · = t),
    (P.G s).weight (P.L l t) • C.input f l t s

/-- X.4.3(2), without assuming stability at the identity. -/
def innerCompact (f : (A ⊤).Q) (s₀ : ↥P.upper) (cI : ℂ) :=
  cI - ∑ s ∈ univ.erase s₀, (P.G s).weight P.M * R.cSI (C.top s) ((C.ambient s).lift f)

end ComparisonMaps

/-- X.4.3, pp. 1188–1190, and X.4.4, pp. 1191–1193. -/
def EndoscopicComparisonStatement : Prop :=
  ∀ {W : Type k} [Group W] [TopologicalSpace W] {T : Type} [CommGroup T]
    {Λ : Type w} [PartialOrder Λ] [Fintype Λ] [OrderTop Λ] (P : Translates W T Λ)
    {Ω : Type i} [PartialOrder Ω] [Fintype Ω] (R : Spectrum.{u,v,k,r,i} W Ω)
    {A B : Λ → Tests.{u,v}} (D : CharacterMaps A B) (C : ComparisonMaps P R (A := A) (B := B))
    (θ : ∀ l, CompactSystem.Row A (B l).Q) (f : (A ⊤).Q),
    let x := fun l => θ l ⊤ f
    (∀ l s, (P.G s).weight P.M =
      (P.L l (P.proj l s)).weight P.M * (P.G s).weight (P.L l (P.proj l s))) ∧
    (∀ (s₀ : ↥P.upper), s₀.val = 1 → (∀ l (t : ↥(P.lower l)), t.val = 1 → barredCentreOrder (P.L l t).D = barredCentreOrder P.M.D) →
      (∀ s, s ≠ s₀ → C.Expands f s) →
      (∀ l t, t ≠ P.proj l s₀ → C.Compatible f x l t) →
      (∀ l, D.compact.Recursion (D.phi l) (θ l)) →
      ∀ (J : ∀ g, (B g).Test →ₗ[ℂ] ℂ), D.ordinary.Recursion J (D.invariant J) →
      (∀ l, let t := P.proj l s₀
            R.SI (C.mid l t) ((C.levi l t).lift (x l)) = D.invariant J l (x l) -
              ∑ u ∈ univ.erase t, (P.L l u).weight P.M * R.SI (C.mid l u) ((C.levi l u).lift (x l))) →
      C.innerCompact f s₀ (D.compactInvariant (fun g => (J g).comp (D.incl g)) ⊤ f) =
        ∑ l, R.SI (C.mid l (P.proj l s₀)) (C.innerTheta f x s₀ l)) ∧
    ((∀ s, C.Expands f s) →
      C.compactE f = ∑ l, ∑ t, (P.L l t).weight P.M * R.SI (C.mid l t) (C.thetaE f l t) ∧
      ∀ (m : Λ) (t₀ : ↥(P.lower m)), (∀ t, t = t₀) → P.L m t₀ = P.M →
      (∀ l, l ≠ m → ∀ t, C.Compatible f x l t) →
      C.compactE f = (∑ l, C.invariantE l (x l)) +
        R.SI (C.mid m t₀) (C.thetaE f m t₀ - (C.levi m t₀).lift (x m)))

end Langlands.Stabilization.Local.WeightedCharacters

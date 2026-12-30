import Langlands.Stabilization.Local.Archimedean.RealDefectLink

/-! # The real map epsilon by local orbital representatives (IX.8.2–3) -/

noncomputable section
open Classical Finset Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.Archimedean
open WeightedReal

universe w r k l p z x b y u a j t

/-- All compact classes, without a restriction on the compact types. -/
def RealLevi.smoothCompact (M : RealLevi) : Submodule ℂ M.Iac :=
  LinearMap.range (M.project.comp (includeCompactTest M.V M.Z M.smooth))

namespace RealKData
variable {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  (D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W)

def FullCompact (q : D.V ⊥) : Prop :=
  ∀ p, (D.chart p).proj q ∈ (D.O p).M.smoothCompact

def FiniteTypes (q : D.V ⊥) : Prop :=
  ∀ p, (D.chart p).proj q ∈ (D.O p).M.finiteClasses

/-- Orbital identity defining the defect map on component generators. -/
def Realizes (f : C.Q) (q : D.V ⊥) : Prop :=
  ∀ p, ∀ δ ∈ (D.chart p).regular, ∀ d, D.transfer d = (D.chart p).embed δ →
    (D.chart p).eval δ q = D.defect d f

/-- Compact representative of the difference of compact integrals. -/
def Correction (f : C.Q) (q : D.V ⊥) : Prop :=
  D.FullCompact q ∧ ∀ p, ∀ δ ∈ (D.chart p).regular, ∀ d, D.transfer d = (D.chart p).embed δ →
    (D.chart p).eval δ q = D.compactDefect d f

def AdmitsCorrection : Prop := ∀ f, ∃ q, D.Correction f q

/-- The compact summand of IX.8.3. -/
def correction (h : D.AdmitsCorrection) (f : C.Q) : D.V ⊥ := (h f).choose

/-- The global definition of IX.8.3. -/
def epsilon (h : D.AdmitsCorrection) (f : C.Q) : D.V ⊥ := D.correction h f - D.thetaDefect f

/-- Semisimple points and regular orbital generators. Each generator has a
semisimple point of its support. All generators admit transfer presentations,
and their orbital evaluations detect almost compact classes. -/
structure Locus where
  ss : ∀ p, Set (rationalPoints (D.O p).M.G)
  elliptic : ∀ p, Set (D.O p).D
  meets : ∀ p, ∀ δ ∈ (D.chart p).regular, ∃ pt : ss p, ∀ U, IsOpen U → pt.val ∈ U →
    ¬ (D.O p).M.Avoids δ U
  present : ∀ p, ∀ δ ∈ (D.chart p).regular, ∃ d, D.transfer d = (D.chart p).embed δ
  separates : ∀ q q', (∀ p, ∀ δ ∈ (D.chart p).regular,
    (D.chart p).eval δ q = (D.chart p).eval δ q') → q = q'

namespace Locus
variable {D} (S : D.Locus)

/-- The orbital criterion for cuspidality on the regular generators. -/
def Cusp (q : D.V ⊥) : Prop :=
  ∀ p, ∀ δ ∈ (D.chart p).regular, δ ∉ S.elliptic p → (D.chart p).eval δ q = 0

/-- The local conclusion of IX.8.2 on the components, restricted to the
input space of IX.8.3. The representative may depend on the point. -/
def LocalRepresentatives : Prop :=
  ∀ (f : C.Q) p (pt : S.ss p), ∃ U, IsOpen U ∧ pt.val ∈ U ∧
    ∃ q, D.FullCompact q ∧ S.Cusp q ∧ ∀ δ ∈ (D.chart p).regular,
      ¬ (D.O p).M.Avoids δ U → ∀ d, D.transfer d = (D.chart p).embed δ →
        (D.chart p).eval δ q = D.defect d f

/-- The partition of unity input. For an arbitrary system of neighbourhoods,
the cutoffs are subordinate on regular orbital generators and sum to one
where the orbits meet a prescribed compact set. Multiplication followed by
extension from one component takes almost compact classes to compact ones. -/
def Partitions : Prop :=
  ∀ (p : D.K) (H : Set (rationalPoints (D.O p).M.G)), IsCompact H →
    ∀ (U : S.ss p → Set (rationalPoints (D.O p).M.G)), (∀ pt, IsOpen (U pt)) →
    (∀ pt, pt.val ∈ U pt) →
    ∃ (n : ℕ) (pt : Fin n → S.ss p) (ρ : Fin n → (D.O p).D → ℂ)
      (mul : Fin n → Module.End ℂ (D.V ⊥)),
      (∀ i q, D.FullCompact (mul i q)) ∧
      (∀ i q t, t ≠ p → ∀ δ ∈ (D.chart t).regular, (D.chart t).eval δ (mul i q) = 0) ∧
      (∀ i q, ∀ δ ∈ (D.chart p).regular,
        (D.chart p).eval δ (mul i q) = ρ i δ * (D.chart p).eval δ q) ∧
      (∀ i, ∀ δ ∈ (D.chart p).regular, (D.O p).M.Avoids δ (U (pt i)) → ρ i δ = 0) ∧
      ∀ δ ∈ (D.chart p).regular, ¬ (D.O p).M.Avoids δ H → ∑ i, ρ i δ = 1

end Locus
end RealKData

/-- Global construction, uniqueness, linearity, cuspidality and the preliminary
compact plus finite decomposition from IX.8.3. -/
def RealEpsilonStatement : Prop :=
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W) (S : D.Locus),
    D.ComponentLink → D.CompactBound → S.LocalRepresentatives → S.Partitions →
    (∀ f, S.Cusp (D.thetaDefect f)) → (∀ f, D.FiniteTypes (D.thetaDefect f)) →
    D.AdmitsCorrection ∧ ∀ h : D.AdmitsCorrection,
      IsLinearMap ℂ (D.epsilon h) ∧ IsLinearMap ℂ (D.correction h) ∧
      ∀ f, S.Cusp (D.epsilon h f) ∧ S.Cusp (D.correction h f) ∧
        (∀ q, D.Realizes f q ↔ q = D.epsilon h f) ∧
        (∀ q, D.Correction f q ↔ q = D.correction h f) ∧
        ∃ g k, D.FullCompact g ∧ S.Cusp g ∧ D.FiniteTypes k ∧ S.Cusp k ∧ D.epsilon h f = g + k

end Langlands.Stabilization.Local.Archimedean

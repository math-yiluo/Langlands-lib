import Langlands.Representation.Aubert.ActualCutComplex
import Langlands.Representation.Aubert.Twisted.Orientation
import Langlands.Representation.Aubert.Twisted.Jacquet
import Langlands.Endoscopy.InductionTransport
import Langlands.Endoscopy.GLTwist
import Langlands.Group.GL.CompactOpen

/-! # The pinned involution on the GL Aubert complex -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TwistedAubert

open Aubert Aubert.ActualCutComplex Aubert.Twisted Aubert.General.GroupTransport
open GeneralLinear InductionTransport

universe uF uE uV

/-- The reversal of the simple roots, indexed starting at zero. -/
def roots (n : ℕ) : Equiv.Perm (Fin (n - 1)) := Fin.revPerm

abbrev Cuts (n : ℕ) := Finset (Fin (n - 1))

/-- Used on both the standard subset and its complement, the cut set. -/
def reflect {n : ℕ} (s : Cuts n) : Cuts n := s.map (roots n).toEmbedding

/-- Weight on a stable summand in the alternating trace in cut degrees. -/
def traceWeight {n : ℕ} (s : Cuts n) : ℂ := (-1 : ℂ) ^ s.card * orientationSign (roots n) s

/-- The sign for each stable set counts orbits, represented by their least elements.
The example uses the Borel in GL₃. -/
def ReversalSignsStatement : Prop :=
  (∀ (n : ℕ) (s : Cuts n), reflect s = s →
    traceWeight s = (-1 : ℂ) ^ (s.filter fun i => i ≤ roots n i).card) ∧
  (let s : Cuts 3 := Finset.univ
   roots 3 = Equiv.swap 0 1 ∧ reflect s = s ∧ orientationSign (roots 3) s = -1 ∧
     traceWeight s = -1)

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{uE} p} (D : E.TopologicalData) {n : ℕ}

variable (θ : letI := D.topology; (GeneralLinear n E.Carrier) ≃ₜ* (GeneralLinear n E.Carrier))

/-- The target of a component is indexed by `s`, its source by `reflect s`. -/
structure Matches : Prop where
  parabolic : ∀ (s : Cuts n) (g : GeneralLinear n E.Carrier),
    g ∈ (shape (reflect s)).parabolic E.Carrier ↔ θ g ∈ (shape s).parabolic E.Carrier
  levi : ∀ (s : Cuts n) (g : GeneralLinear n E.Carrier),
    g ∈ (shape (reflect s)).leviSubgroup E.Carrier ↔ θ g ∈ (shape s).leviSubgroup E.Carrier
  radical : ∀ (s : Cuts n) (g : GeneralLinear n E.Carrier),
    g ∈ (shape (reflect s)).unipotentSubgroup E.Carrier ↔ θ g ∈ (shape s).unipotentSubgroup E.Carrier
  half : letI := D.topology
         ∀ (s : Cuts n) (b : (shape (reflect s)).parabolic E.Carrier),
           D.parabolicHalfModulus (shape s) (subgroupEquiv θ (parabolic s) b) =
             D.parabolicHalfModulus (shape (reflect s)) b

variable (A : letI := D.topology; SmoothRep.{0,uE,uV} ℂ (GeneralLinear n E.Carrier))

abbrev action : Representation ℂ (GeneralLinear n E.Carrier) A := letI := D.topology; A.representation

variable (T : A ≃ₗ[ℂ] A)
  (hT : ∀ (g : GeneralLinear n E.Carrier) (v : A), T ((action D A) g v) = (action D A) (θ g) (T v))
  (m : Matches D θ)

/-- Pass from the block quotient to the trivial-character ambient quotient. -/
def ambient (s : Cuts n) : (shape s).JacquetModule (action D A) ≃ₗ[ℂ]
    Jacquet.Localization.Coinvariants (action D A) ((shape s).unipotentSubgroup E.Carrier) 1 :=
  ((shape s).jacquetModuleEquiv (action D A)).trans
    (Submodule.quotEquivOfEq _ _ (Jacquet.Localization.relations_one (action D A)
      ((shape s).unipotentSubgroup E.Carrier))).symm

/-- The coefficient intertwiner, expressed on the actual block Jacquet modules. -/
def coefficient (s : Cuts n) : (shape (reflect s)).JacquetModule (action D A) ≃ₗ[ℂ]
    (shape s).JacquetModule (action D A) :=
  letI := D.topology
  letI := D.generalLinearNonarchimedean n
  (ambient D A (reflect s)).trans
    ((jacquetMap θ A T hT (m.radical s)).trans (ambient D A s).symm)

/-- The normalized Jacquet action inflated to the upper block parabolic. -/
abbrev inflated (s : Cuts n) :=
  (D.normalizedJacquet (shape s) (action D A)).comp ((shape s).leviProjection E.Carrier)

/-- The value square for the inflated normalized action. -/
def Compatible : Prop :=
  letI := D.topology
  ∀ (s : Cuts n) (b : (shape (reflect s)).parabolic E.Carrier)
      (x : (shape (reflect s)).JacquetModule (action D A)),
    coefficient D θ A T hT m s (inflated D A (reflect s) b x) =
      inflated D A s (subgroupEquiv θ (m.parabolic s) b) (coefficient D θ A T hT m s x)

/-- Bundle the actual positive half modulus with its smoothness. -/
def half (s : Cuts n) :
    letI := D.topology; Induction.SmoothCharacter ℂ ((shape s).parabolic E.Carrier) :=
  letI := D.topology
  ⟨D.parabolicHalfModulus (shape s), D.isOpen_ker_parabolicHalfModulus (shape s)⟩

variable (c : Compatible D θ A T hT m)

/-- Match the two normalizations separately before applying smooth induction. -/
def change (s : Cuts n) :
    letI := D.topology
    Change θ (half D (reflect s)) (half D s) (inflated D A (reflect s)) (inflated D A s) :=
  letI := D.topology
  ⟨m.parabolic s, m.half s, coefficient D θ A T hT m s, c s⟩

/-- Unsigned transport of the actual normalized induction of normalized Jacquet. -/
def unsigned (s : Cuts n) : Term D (action D A) (reflect s) ≃ₗ[ℂ] Term D (action D A) s :=
  letI := D.topology
  letI := D.generalLinearTopologicalGroup n
  (change D θ A T hT m c s).pullback.toLinearEquiv

/-- Compatibility with quotient maps and with the pointwise projections of induced
functions. Both squares are unsigned. -/
def Squares : Prop :=
  let ρ := action D A
  let q := coefficient D θ A T hT m
  let u := unsigned D θ A T hT m c
  letI := D.topology
  (∀ (s : Cuts n) (v : A),
    q s ((shape (reflect s)).jacquetMk ρ v) = (shape s).jacquetMk ρ (T v)) ∧
  (∀ (s : Cuts n) (f : Term D ρ (reflect s)) (g : GeneralLinear n E.Carrier),
    Induction.eval _ _ (u s f) g = q s (Induction.eval _ _ f (θ.symm g))) ∧
  ∀ (s t : Cuts n) (h : s ⊆ t),
    let hr : reflect s ⊆ reflect t := Finset.map_subset_map.mpr h
    (∀ (x : (shape (reflect s)).JacquetModule ρ),
      q t (Transition.quotient ρ (unipotentSubgroup_le_of_cuts_subset (by simpa using hr)) x) =
        Transition.quotient ρ (unipotentSubgroup_le_of_cuts_subset (by simpa using h)) (q s x)) ∧
    (∀ f : Term D ρ (reflect s),
      u t (transition D ρ hr f) = transition D ρ h (u s f))

/-- The determinant factor is taken on the source of the component. The finite
product in `Degree` realizes the graded direct sum in each degree. -/
def signedDegree (B : CutComplex.Diagram.{0,uV} (Fin (n - 1)))
    (u : ∀ s : Cuts n, B.Obj (reflect s) ≃ₗ[ℂ] B.Obj s) (k : ℕ) :
    B.Degree k →ₗ[ℂ] B.Degree k :=
  LinearMap.pi fun s : {s : Cuts n // s.card = k} =>
    let t : {s : Cuts n // s.card = k} := ⟨reflect s.1, (Finset.card_map _).trans s.2⟩
    orientationSign (roots n) t.1 • ((u s.1).toLinearMap.comp
      (LinearMap.proj (φ := fun i : {s : Cuts n // s.card = k} => B.Obj i.1) t))

/-- The purely diagrammatic implication uses only the unsigned squares and the
orientation identity, independently of the induction and Jacquet models. -/
def AssemblyStatement : Prop :=
  ∀ (n : ℕ) (B : CutComplex.Diagram.{0,uV} (Fin (n - 1)))
    (u : ∀ s : Cuts n, B.Obj (reflect s) ≃ₗ[ℂ] B.Obj s),
    (∀ (s t : Cuts n) (h : s ⊆ t) (x : B.Obj (reflect s)),
      u t (B.map (show reflect s ⊆ reflect t from Finset.map_subset_map.mpr h) x) =
        B.map h (u s x)) →
    ∀ (k : ℕ) (x : B.Degree k),
      signedDegree B u (k + 1) (B.degreeDifferential k x) =
        B.degreeDifferential k (signedDegree B u k x)

/-- The signed action on each actual GL degree. -/
def signed (k : ℕ) :
    let X := (diagram D (action D A)).Degree k
    X →ₗ[ℂ] X :=
  signedDegree (diagram D (action D A)) (unsigned D θ A T hT m c) k

/-- The group action and differential are those of `ActualCutComplex`. The
square formula works without normalizing the intertwiner to have order two. -/
def ActionLaws : Prop :=
  letI := D.topology
  let ρ := action D A
  let L := signed D θ A T hT m c
  ∀ (k : ℕ) (x : (diagram D ρ).Degree k),
    (∀ g : GeneralLinear n E.Carrier,
      L k (degreeRepresentation D ρ k g x) = degreeRepresentation D ρ k (θ g) (L k x)) ∧
    L (k + 1) (differential D ρ k x) = differential D ρ k (L k x) ∧
    (∀ (s : {s : Cuts n // s.card = k}) (g : GeneralLinear n E.Carrier) (v : A),
      Induction.eval _ _ (x s) g = (shape s.1).jacquetMk ρ v →
      Induction.eval _ _ (L k (L k x) s) g = (shape s.1).jacquetMk ρ (T (T v))) ∧
    (Function.Involutive T → L k (L k x) = x)

/-- Pinned GL transport. The geometric matching and both functorial squares are
conclusions. No hypothesis about cohomology is used. -/
def GLChainStatement : Prop :=
  ReversalSignsStatement ∧
  ∀ (p : ℕ) [Fact p.Prime] (E : PadicField.{uE} p) (D : E.TopologicalData)
    (F : Type uF) [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (n : ℕ),
    letI := D.topology
    letI := D.valuativeRel
    letI := D.localField
    ∀ hc : Continuous σ,
      let θ := glTwistContinuous σ n hσ hc
      (∀ J : Cuts n, reflect (Finset.univ \ J) = Finset.univ \ reflect J) ∧
      Matches D θ ∧
      ∀ (m : Matches D θ) (A : SmoothRep.{0,uE,uV} ℂ (GeneralLinear n E.Carrier))
        (T : A ≃ₗ[ℂ] A)
        (hT : ∀ (g : GeneralLinear n E.Carrier) (v : A),
          T (A.representation g v) = A.representation (θ g) (T v)),
        Compatible D θ A T hT m ∧
        ∀ c : Compatible D θ A T hT m,
          Squares D θ A T hT m c ∧ ActionLaws D θ A T hT m c

end Langlands.Endoscopy.TwistedAubert

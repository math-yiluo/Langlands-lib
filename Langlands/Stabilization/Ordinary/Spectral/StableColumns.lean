import Langlands.Stabilization.Ordinary.Spectral.ColumnAssembly

/-! Support of the principal stable column from the discrete slices at the inducing sites. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 95000

open Set MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral

open DiscreteInduction LeviInputs.Level

universe u z k m l n d r p v w b e f g
variable {F : Type} [Field F] [NumberField F] {J : Type z} {B : Diagram.{u,z} F J}
    {P : Diagram.Parameters.{u,z,k} B} {C : Diagram.Parameters.Characters.{u,z,k,m} P}
    {i : J} {t : ℝ}

namespace DiscreteInduction.Diagram.Parameters.Characters

variable (C) (i)

abbrev StableCoordinates (hq : (B.site i).S.G.toMultipleGroup.IsQuasiSplit) (t : ℝ) :=
  Σ ν, (C.basis i hq t ν).Index

def stableSupport (hq : (B.site i).S.G.toMultipleGroup.IsQuasiSplit) (t : ℝ) :
    Set (C.StableCoordinates i hq t) :=
  {x | x.2 ∈ (C.basis i hq t x.1).stable}

def stableEntry (hq : (B.site i).S.G.toMultipleGroup.IsQuasiSplit) (t : ℝ)
    (x : C.StableCoordinates i hq t) : ℂ := (C.basis i hq t x.1).coeff x.2

variable {C i} (hq : (B.site i).S.G.toMultipleGroup.IsQuasiSplit)
    {R : P.Radii} {V : ∀ i, B.Auxiliary i}
    (h : Covers.{u,z,k,e,f,g,m} C R V) (hc : C.Compatible) (ht : 0 ≤ t)
include h hc ht

theorem Covers.support : Function.support (C.stableEntry i hq t) ⊆ C.stableSupport i hq t := by
  intro x hx
  exact Classical.byContradiction fun hn => hx (h.supported hc ht hq x.1 x.2 hn)

include hq in
theorem Covers.cancelled_quasi : C.Cancelled i t := by
  intro ν ρ
  rw [(h.compared.induction hc i t ht ν).1.assembled_eq hc,
    (C.rep i t ν).endoscopic_quasi hq]

end DiscreteInduction.Diagram.Parameters.Characters

namespace OrbitRows.Induction.Placement

attribute [local instance] OrbitRows.rep GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

variable {A : OrbitRows.{d,r,p,v,w} F} {H : A.Induction} {E : OrbitMeasure.Extension H.parts}
    {G : GlobalLabels.{u} A.families t} (Q : Placement.{d,r,p,v,w,u,z,k,m,l,n} E G C)
    (j : A.Datum)

/-- Outside pairs of the distinguished stable datum, both at the target
and before proper induction. The entries are the adelic residual coefficients. -/
structure StablePairs where
  quasi : (B.site Q.site).S.G.toMultipleGroup.IsQuasiSplit
  lower : ∀ M, (B.site (Q.place M)).S.G.toMultipleGroup.IsQuasiSplit
  top : A.Φ j → Type l
  tag : ∀ φ, top φ → C.StableCoordinates Q.site quasi t
  label : ∀ M : ↥(Iio A.levi), (A.stable j).disc M.val → Type n
  loc : ∀ M ρ, label M ρ → C.StableCoordinates (Q.place M) (lower M) t
  factor : ∀ a : (A.stable j).Sources, label a.1.1 a.2 → ℂ
  diagonal : ∀ φ, HasSum (fun c => C.stableEntry Q.site quasi t (tag φ c)) (H.disc j φ)
  proper : ∀ a : (A.stable j).Sources, HasSum (fun c =>
    C.stableEntry (Q.place a.1.1) (lower a.1.1) t (loc a.1.1 a.2 c) * factor a c)
    (H.weight j a)

namespace StablePairs

variable {Q j} (Z : Q.StablePairs j)

def domain : Set (A.Φ j) :=
  {φ | (∃ c, Z.tag φ c ∈ C.stableSupport Q.site Z.quasi t) ∨
    ∃ a : (A.stable j).Sources, (A.stable j).inducedLabel a = φ ∧
      ∃ c, Z.loc a.1.1 a.2 c ∈ C.stableSupport (Q.place a.1.1) (Z.lower a.1.1) t}

variable {R : P.Radii} {V : ∀ i, B.Auxiliary i}
    (cov : Diagram.Parameters.Characters.Covers.{u,z,k,e,f,g,m} C R V)
    (hc : C.Compatible) (ht : 0 ≤ t)
include cov hc ht

theorem discrete_support : Function.support (H.disc j) ⊆ Z.domain := by
  intro φ hφ
  left
  by_contra hn
  apply hφ
  apply (Z.diagonal φ).unique
  refine hasSum_zero.congr_fun fun c => ?_
  by_contra hne
  exact hn ⟨c, cov.support Z.quasi hc ht hne⟩

theorem induced_support (a : (A.stable j).Sources) (ha : H.weight j a ≠ 0) :
    (A.stable j).inducedLabel a ∈ Z.domain := by
  refine Or.inr ⟨a,rfl,?_⟩
  by_contra hn
  apply ha
  apply (Z.proper a).unique
  refine hasSum_zero.congr_fun fun c => mul_eq_zero_of_left ?_ _
  by_contra hne
  exact hn ⟨c, cov.support (Z.lower a.1.1) hc ht hne⟩

theorem support (D : OutsideData G) (hr : Q.Ratios D) (h : H.Compatible)
    (U : ∀ a, H.Branches.{d,r,p,v,w,b} a) (X : ∀ a, (U a).Extensions Q.terms)
    (hi : ∀ a, (X a).Identities) (ha : ∀ a, Summable (U a).term)
    (hj : A.weight j ≠ 0) (I : (A.matrix j).Inverse)
    (hf : (A.matrix j).HasColumns (A.coeff j))
    (lower : ∀ g, g ≠ j → A.coeff g = H.predicted g)
    (inside : ∀ π, A.coefficient (E.embed π) = spectralCoefficient D A.levi π)
    (outside : ∀ y, y ∉ range E.embed → A.coefficient y = 0) :
    Function.support (A.coeff j) ⊆ Z.domain :=
  Q.support D (cov.cancelled_quasi Z.quasi hc ht)
    (fun M => cov.cancelled_quasi (Z.lower M) hc ht) hr h U X hi ha j hj I hf lower
    inside outside (Z.discrete_support cov hc ht) (Z.induced_support cov hc ht)

end StablePairs
end OrbitRows.Induction.Placement
end Langlands.Stabilization.Ordinary.Spectral

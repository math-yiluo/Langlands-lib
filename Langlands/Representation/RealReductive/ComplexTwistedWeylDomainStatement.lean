import Langlands.Representation.RealReductive.TwistedWeylTorus

/-! # The compact domain of a twisted Weyl formula -/

namespace Langlands.RealReductive

open Set Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open scoped Matrix.Norms.L2Operator _root_.Topology

set_option autoImplicit false

variable {n : ℕ}

local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "Reg" => ClozelRealPlace.IsRegular

variable (n) in
/-- The centralizer of a regular unitary parameter is compact, and its Lie algebra
is constant along the regular parameters in its translate. The compact twisted
saturation of those parameters contains an invariant neighborhood of the seed. -/
def ComplexTwistedWeylDomainStatement : Prop :=
  ∀ (σ : AlgebraInvolution ℝ A) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : A, σ X () = J * star (X ()) * J) →
    ∀ a : K, Reg (σ.twistedNorm a.val) →
      let T := twistedCentralizer σ.inverseUnits a.val
      T ≤ K ∧ IsCompact (T : Set G) ∧
      (∀ t : T, Reg (σ.twistedNorm (t.val * a.val)) →
        twistedCentralizerLie σ (t.val * a.val) = twistedCentralizerLie σ a.val) ∧
      ∃ U : Set K, IsOpen U ∧ a ∈ U ∧
        (∀ k ∈ U, ∃ t : T, Reg (σ.twistedNorm (t.val * a.val)) ∧
          IsTwistedConjugate K σ.inverseUnits (t.val * a.val) k.val) ∧
        (∀ k l : K, IsTwistedConjugate K σ.inverseUnits k.val l.val → k ∈ U → l ∈ U)

end Langlands.RealReductive

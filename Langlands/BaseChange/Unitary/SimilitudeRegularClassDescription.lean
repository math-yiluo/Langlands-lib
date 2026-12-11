import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.TwistedFiniteness

/-! # The regular class description for unramified unitary similitudes

Proof of `UnramifiedSimilitudeRegularClassDescription`: for a regular semisimple similitude
`γ`, the algebras `M[γ]` and `M[γ_L]` are the commutants of the matrices, their field factors
carry the adjoint and the cyclic norm, the ordinary classes in the stable class of `γ` and the
twisted classes of the norms of `γ` are classified by their parameters up to the stated
equivalences, and both families of classes are finite. This follows Labesse, Astérisque 257
(1999), §2.5 (pp. 61–62). -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Langlands.Shimura.KottwitzLocal Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

/-- The regular class description for unramified unitary similitudes. -/
theorem unramifiedSimilitudeRegularClassDescription :
    UnramifiedSimilitudeRegularClassDescription D := by
  intro γ hγ X Y γL
  have hγL := D.regular_baseChange hγ
  refine ⟨D.base.inRegularAlgebra_iff hγ, D.upper.inRegularAlgebra_iff hγL,
    D.base.exists_adjointNormsOnFactors hγ, D.exists_upperFieldFactors hγ,
    fun x => D.base.exists_regularGram hγ x.property, fun a ha => ?_,
    fun x x' a a' hx hx' => D.base.isConjugate_iff_isEquivalentRegularGram hγ
      (x.property.1.symm.trans x'.property.1) hx hx',
    fun δ => D.exists_twistedClassParameter hγ δ.property, fun a b c hp => ?_,
    fun δ δ' a b a' b' c c' hp hp' hδ hδ' =>
      D.isTwistedConjugate_iff_isEquivalentTwistedParameter hγ hp hp' hδ hδ',
    D.base.nonempty_ordinaryRepresentatives hγ, D.nonempty_twistedRepresentatives hγ⟩
  · obtain ⟨x, hx, hpres⟩ := D.base.exists_ordinaryClass hγ ha
    exact ⟨⟨x, hx⟩, hpres⟩
  · obtain ⟨δ, hδ, hpres⟩ := D.exists_twistedClass hp
    exact ⟨⟨δ, hδ⟩, hpres⟩

end Langlands.BaseChange.Unitary

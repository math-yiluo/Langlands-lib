import Langlands.Stabilization.Geometric.Descent.WeylIntegralityLocal

/-! # Arthur's (1.5) at a single place: integral conjugacy of a semisimple class -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison Global Global.AdelicGroupPoints

/-- Kottwitz, Proposition 7.1 and Corollary 7.3, in the form used after Arthur's (1.5).
Let `q : G → Q` be a quotient by a central induced torus over a field `k` of characteristic
zero, let `L` be a nonarchimedean local field over `k`, and let `K ⊆ G(L)` be the image of
the integral points of a reductive model of `G_L`. Let `x ∈ Q(k)` be semisimple, with the
lowest nonzero coefficient of its generalized Weyl polynomial a unit in `L`. If `g ∈ G(L)`
conjugates the image of `x` in `Q(L)` into `q(K)`, then the intersection
`{u ∈ H(L) | g u g⁻¹ ∈ K}`, for `H` the preimage of the neutral centralizer, is the image of
the integral points of a reductive model of `H_L`, and every other such `g'` has the form
`c g a` with `c ∈ K` and `a ∈ H(L)`. -/
def LocalDescendantLevelsStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (L : Type u) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra k L]
    (Z : CommGroupScheme (Spec (CommRingCat.of k))) (G Q : GroupScheme (Spec (CommRingCat.of k)))
    (i : Z.toGrp ⟶ G) (q : G ⟶ Q) (h : CentralQuotient i q)
    (M : LocalFieldIntegralModel L (baseChanged k L G)), IsReductive M.group →
    ∀ x : rationalPoints Q, SemisimplePoint.IsSemisimple x →
      ValuativeRel.valuation L (algebraMap k L (weylDiscriminant h.target x)) = 1 →
      ∀ g : G.affinePoints (CommAlgCat.of k L),
        G.affinePointsTarget q (CommAlgCat.of k L) g *
            GaloisPoint.extend k L Q (rationalCoeffEquiv k Q x) *
            (G.affinePointsTarget q (CommAlgCat.of k L) g)⁻¹ ∈
          (M.coefficientIntegralPoints k L).map (G.affinePointsTarget q (CommAlgCat.of k L)) →
        (∃ N : LocalFieldIntegralModel L (baseChanged k L (descendant h.target x q)),
          IsReductive N.group ∧
            N.coefficientIntegralPoints k L = (M.coefficientIntegralPoints k L).comap
              ((MulAut.conj g).toMonoidHom.comp
                ((descendant h.target x q).affinePointsTarget (descendantι h.target x q)
                  (CommAlgCat.of k L)))) ∧
        ∀ g' : G.affinePoints (CommAlgCat.of k L),
          G.affinePointsTarget q (CommAlgCat.of k L) g' *
              GaloisPoint.extend k L Q (rationalCoeffEquiv k Q x) *
              (G.affinePointsTarget q (CommAlgCat.of k L) g')⁻¹ ∈
            (M.coefficientIntegralPoints k L).map (G.affinePointsTarget q (CommAlgCat.of k L)) →
          ∃ c ∈ M.coefficientIntegralPoints k L,
            ∃ a : (descendant h.target x q).affinePoints (CommAlgCat.of k L),
              g' = c * g * (descendant h.target x q).affinePointsTarget
                (descendantι h.target x q) (CommAlgCat.of k L) a

section Reduction

variable {F : Type u} [Field F] [NumberField F]

attribute [local instance] completionValuativeRel completionLocalField

/-- The component at a finite place of a rational section is its extension of scalars. -/
theorem localSection_inr {Q : GroupScheme (Spec (CommRingCat.of F))} (x : rationalPoints Q)
    (v : FinitePlace F) :
    localSection x (.inr v) =
      GaloisPoint.extend F (FiniteCompletion F v) Q (rationalCoeffEquiv F Q x) := by
  change Lie.affineMap Q (adeleProjection F (.inr v))
      (Lie.affineMap Q (Algebra.ofId F _) (rationalCoeffEquiv F Q x)) =
    Lie.affineMap Q (Algebra.ofId F (FiniteCompletion F v)) (rationalCoeffEquiv F Q x)
  rw [← Lie.affineMap_comp]
  have he : (adeleProjection F (.inr v)).comp
      (Algebra.ofId F (NumberField.AdeleRing (NumberField.RingOfIntegers F) F)) =
      Algebra.ofId F (FiniteCompletion F v) := by ext
  exact congrArg (fun f => Lie.affineMap Q f (rationalCoeffEquiv F Q x)) he

/-- A unit at `v` is a unit for the canonical valuation of the completion. -/
theorem valuation_algebraMap_eq_one {v : FinitePlace F} {a : F} (ha : v.valuation F a = 1) :
    ValuativeRel.valuation (FiniteCompletion F v) (algebraMap F (FiniteCompletion F v) a) = 1 := by
  have h1 : Valued.v (algebraMap F (FiniteCompletion F v) a) = 1 := by
    change Valued.v (a : v.adicCompletion F) = 1
    rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation', ha]
  rw [← map_one (ValuativeRel.valuation (FiniteCompletion F v)), ← Valuation.veq_iff_eq,
    ValuativeRel.veq_def]
  constructor
  · change Valued.v _ ≤ Valued.v _
    rw [h1, map_one]
  · change Valued.v _ ≤ Valued.v _
    rw [h1, map_one]

/-- Integrality at `v` of an element of `F` through the canonical integers of the completion. -/
theorem valuation_le_one_of_mem {v : FinitePlace F} {a : F}
    (ha : algebraMap F (FiniteCompletion F v) a ∈ 𝒪[FiniteCompletion F v]) :
    v.valuation F a ≤ 1 := by
  rw [FiniteCompletion.mem_canonicalIntegers_iff] at ha
  have h := (diagonalPolynomial_integral_iff F (Polynomial.C a) v 0).mp
  simp only [diagonalPolynomial, Polynomial.map_C, Polynomial.coeff_C_zero] at h
  exact h ha

/-- Arthur's (1.5) follows from the two local statements at the finite places outside `S`. -/
theorem descendantLevelsStatement_of_local (hw : LocalWeylIntegralityStatement.{u})
    (hd : LocalDescendantLevelsStatement.{u}) : DescendantLevelsStatement.{u} := by
  intro F _ _ Z G Q i q h S K x hK hx hadm g hg
  obtain ⟨hinf, -, hunit⟩ := (admissible_singleton_iff F S _).mp hadm
  -- the conjugation hypothesis at a finite place, in the local form
  have hloc : ∀ (g : AdelicGroupPoints F G), CarriesOutside q S K x g →
      ∀ v : FinitePlace F, Sum.inr v ∉ S →
        G.affinePointsTarget q (CommAlgCat.of F (FiniteCompletion F v)) (atPlace F G (.inr v) g) *
            GaloisPoint.extend F (FiniteCompletion F v) Q (rationalCoeffEquiv F Q x) *
            (G.affinePointsTarget q (CommAlgCat.of F (FiniteCompletion F v))
              (atPlace F G (.inr v) g))⁻¹ ∈
          (K (.inr v)).map (G.affinePointsTarget q (CommAlgCat.of F (FiniteCompletion F v))) := by
    intro g hg v hv
    have h := hg (.inr v) hv
    rw [atPlace_map, localSection_inr] at h
    exact h
  have hint : IntegralOutside F S (weylPolynomial h.target x) := by
    intro v hv n
    obtain ⟨M, hM, hMK⟩ := hK v hv
    have hc := hloc g hg v hv
    rw [← hMK] at hc
    exact valuation_le_one_of_mem (hw F (FiniteCompletion F v) Z G Q i q h M hM x _ hc n)
  have hu : UnitOutside F S (weylDiscriminant h.target x) := hunit hint
  refine ⟨hint, hu, ?_, ?_⟩
  · intro v hv
    obtain ⟨M, hM, hMK⟩ := hK v hv
    have hc := hloc g hg v hv
    rw [← hMK] at hc
    obtain ⟨⟨N, hN, hNK⟩, -⟩ := hd F (FiniteCompletion F v) Z G Q i q h M hM x hx
      (valuation_algebraMap_eq_one (hu v hv)) _ hc
    refine ⟨N, hN, ?_⟩
    rw [hNK, hMK]
    rfl
  · intro g' hg' v hv
    cases v with
    | inl w => exact (hv (hinf w)).elim
    | inr v =>
      obtain ⟨M, hM, hMK⟩ := hK v hv
      have hc := hloc g hg v hv
      have hc' := hloc g' hg' v hv
      rw [← hMK] at hc hc'
      obtain ⟨-, hf⟩ := hd F (FiniteCompletion F v) Z G Q i q h M hM x hx
        (valuation_algebraMap_eq_one (hu v hv)) _ hc
      obtain ⟨c, hcK, a, ha⟩ := hf _ hc'
      rw [hMK] at hcK
      exact ⟨c, hcK, a, ha⟩

end Reduction

end Langlands.Stabilization.Geometric.Descent

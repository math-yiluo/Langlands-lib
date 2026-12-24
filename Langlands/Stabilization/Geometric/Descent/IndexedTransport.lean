import Langlands.Stabilization.Geometric.Descent.PairPermutation
import Langlands.Stabilization.Geometric.Descent.MeasuredPairs

/-! # Pointwise conjugation of indexed unipotent rows -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {i : G.Index}

/-- A single place suffices to recognize equality of rational points. -/
theorem GlobalKGroup.rationalAt_injective (G : GlobalKGroup F) (hS : S.Nonempty) (i : G.Index) :
    Function.Injective (G.rationalAt S i) := by
  obtain ⟨v, hv⟩ := hS
  let l := (G.localization v).component i
  let := (G.component i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component i).G.X.hom
  intro a b h
  have hl : l.onPoints a = l.onPoints b := congrFun h ⟨v, hv⟩
  have he : rationalExtend F (AtPlace F v) (G.component i).G a =
      rationalExtend F (AtPlace F v) (G.component i).G b := by
    have hh := congrArg (rationalPoints.map l.iso.inv) hl
    simpa only [ComponentLocalization.onPoints, MonoidHom.comp_apply, rationalPoints.map_apply,
      Category.assoc, ← Grp.comp_hom_hom, l.iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id] using hh
  apply (rationalCoeffEquiv F (G.component i).G).injective
  apply GaloisPoint.extend_injective F (AtPlace F v) (G.component i).G
  simpa only [baseChangeCoeffEquiv_rationalExtend] using
    congrArg (baseChangeCoeffEquiv F (AtPlace F v) (G.component i).G) he

theorem GlobalCentralExtension.conjugate_of_localLift (q : GlobalCentralExtension G Q)
    (hS : S.Nonempty) {s g : (G.component i).points}
    (l : localLifts q (q.quotientAt S i s)) (hl : l.val = G.rationalAt S i g) :
    ∃ z, g⁻¹ * s * g = rationalPoints.map (q.kernel.embed i) z * s := by
  have h := (mem_localLifts q _ _).mp l.property
  rw [hl] at h
  have he : q.quotientAt S i (g⁻¹ * s * g) = q.quotientAt S i s := by
    unfold GlobalCentralExtension.quotientAt at h ⊢
    simp only [map_mul, map_inv]
    rw [mul_assoc, h.eq, inv_mul_cancel_left]
  have ht := q.quotientAt_eq S i (g⁻¹ * s * g)
  rw [he, q.quotientAt_eq S i s] at ht
  have hq := Q.rationalAt_injective hS (q.index i) (eq_of_heq (Sigma.mk.inj ht).2)
  have hm : g⁻¹ * s * g * s⁻¹ ∈ (rationalPoints.map (q.map i)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← hq, mul_inv_cancel]
  rw [(q.toCentralExtension.componentQuotient i).kernel] at hm
  obtain ⟨z, hz⟩ := hm
  exact ⟨z, by rw [hz, inv_mul_cancel_right]⟩

namespace Descent.InvariantTerm

variable {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {e : A.Γ} (X : InvariantTerm.{u,v,w,r} A e)
    {hb : UnipotentBoundedStatement.{u}} {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    {M : UnipotentIndices.Ratios X.D X.l hb hS}
    (N : NormalizedRows M.lifts (X.H.indices S X.l)) (a : RawInvariant X.character S)

theorem pairAt_unipotentAt (hc : RationalComponentRatioStatement.{u})
    (b : ↥(UnipotentIndices X.H S X.l)) :
    (X.pairAt hc b).unipotentAt S = X.d.inclusion (N.lift b).point.val := by
  have he : X.E.factor (X.pairAt hc b) = UnipotentIndices.rep b :=
    (X.E.factor_eq_iff _ _).mpr rfl
  rw [X.unipotentAt_factor, he, M.point N b]

/-- Invariance of the raw scalars and transport of quotient measures on a pair
of pure rows related by rational conjugation up to a local neutral correction. -/
def PreservesRows : Prop :=
  ∀ (g : (G.component X.i).points) (l : localLifts q (q.quotientAt S X.i X.s)),
    l.val = G.rationalAt S X.i g → ∀ b c, X.d.ConjugateAt l.val (N.lift b) (N.lift c) →
    M.rawAt a c = M.rawAt a b ∧ Nonempty (X.d.OrbitalTransport l (N.lift b).measure (N.lift c).measure)

theorem rowTransport_of_preservesRows (hc : RationalComponentRatioStatement.{u})
    (hp : X.PreservesRows N a) : X.d.RowTransport N (M.rawAt a) := by
  intro g l hl
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  obtain ⟨z, hg⟩ := q.conjugate_of_localLift ⟨_, hS w⟩ l hl
  refine ⟨X.pairPermutation hc hg, fun b => hp g l hl b _ ?_⟩
  rw [hl, ← X.d.conjugateBy_iff hc (X.pairAt_unipotentAt N hc b) (X.pairAt_unipotentAt N hc _)]
  exact (X.pairPermutation_iff hc hg b _).mp rfl

theorem preservesRows_of_rowTransport (hloc : ∀ b, X.d.Transportable (N.lift b))
    (ht : X.d.RowTransport N (M.rawAt a)) : X.PreservesRows N a := by
  intro g l hl b c hbc
  obtain ⟨σ, hσ⟩ := ht g l hl
  obtain ⟨hraw, ⟨P⟩⟩ := hσ b
  have h := (P.orbitalRatio X.compatible (a := (N.lift b).label) (b := (N.lift (σ b)).label)
    rfl rfl (N.lift b).normalized (N.lift (σ b)).normalized).1
  have he := (X.d.translatedLabel_iff X.compatible l _ _ (hloc b) (N.detects c)).mpr hbc
  have eq := M.distinct N (σ b) c
    ((N.lift (σ b)).isConj_of_label_eq _ (N.detects c) (h.symm.trans he))
  rw [← eq]
  exact ⟨hraw, ⟨P⟩⟩

end Descent.InvariantTerm
end Langlands.Stabilization.Geometric

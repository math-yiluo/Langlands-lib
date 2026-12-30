import Langlands.Endoscopy.Archimedean.EllipticCompact
import Langlands.Endoscopy.Archimedean.FullDiscreteTypesProof
import Langlands.Endoscopy.Archimedean.NormalizerSplitProof
import Langlands.Endoscopy.Archimedean.SemistandardSplitsProof
import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.Bridge.ZeroLeviInnerType
import Langlands.Representation.RealReductive.CartanFullLeviDiscreteSeries
import Langlands.Representation.RealReductive.CayleyRankOneCartan
import Langlands.Representation.RealReductive.DiscreteSeriesExistenceProof
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.ZeroLeviCuspidality

/-! # Finiteness of the elliptic indices detected by one compact representation -/

noncomputable section
open Langlands.RealReductive Langlands.Archimedean MeasureTheory
open scoped Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.Endoscopy.Archimedean

universe u v w d k

namespace EllipticCompact

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P₀ P Q : ParabolicPair R} {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
  {I : Type k} {m : ℕ} {τ : R.maximalCompact →* Matrix (Fin m) (Fin m) ℂ}

set_option maxHeartbeats 800000 in
private theorem discrete_restriction (π : HilbertRepresentation.{u,w} P.leviSubgroup)
    (hπ : P.leviGroup.IsIrreducibleDiscreteSeries π) (ν : P.ComplexDual)
    (he : ∀ Y x, π.action (P.splitPartExp Y) x = Complex.exp (ν Y) • x) :
    P.zeroLevi.IsIrreducibleDiscreteSeries (π.restrictToZeroLevi P) := by
  have hirr : (π.restrictToZeroLevi P).IsIrreducible := by
    refine ⟨hπ.1.1, fun W hc hw => hπ.1.2 W hc ?_⟩
    intro g x hx
    let y : P.leviSubgroup := ⟨P.zeroLeviPart g, (P.zeroLeviPart g).property.1⟩
    have hg : y * P.splitPartExp (P.splitCoord g) = g :=
      Subtype.ext (P.zeroLeviPart_mul_splitPartExp g)
    rw [← hg, map_mul, mul_apply_eq_comp, he]
    exact hw (P.zeroLeviPart g) _ (W.smul_mem _ hx)
  let _ := P.leviGroup.t2Space
  let _ := P.leviGroup.locallyCompactSpace_zeroGroup
  let μ : Measure P.leviGroup.zeroGroup := Measure.haar
  let _ : μ.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure P.leviGroup.zeroGroup).IsHaarMeasure
  have hd := P.leviGroup.isDiscreteSeries_of_irreducibleDiscreteSeries μ hπ
  have hu := P.isUnitary_restrictToZeroLevi_of_isUnitaryOnZeroGroup π hd.1
  exact ⟨hirr, P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary _ hirr hu,
    inferInstanceAs (MeasurableSpace P.zeroLevi.zeroGroup),
    inferInstanceAs (BorelSpace P.zeroLevi.zeroGroup),
    μ.map P.leviZeroSliceEquiv, P.leviZeroSliceEquiv.isHaarMeasure_map μ,
    P.isDiscreteSeries_restrictToZeroLevi π hd⟩

private theorem detected {σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup}
    {ν : P.ComplexDual} (ht : Continuous τ)
    (h : intertwiners (P.normalizedInduction σ ν).action R.maximalCompact m τ ≠ ⊥) :
    intertwiners σ.action P.zeroLevi.maximalCompact m (τ.comp P.zeroLeviCompactInclusion) ≠ ⊥ := by
  obtain ⟨T,hm,hn⟩ := (Submodule.ne_bot_iff _).mp h
  let f := ParabolicPair.compactFrobenius σ ν τ ht
  refine (Submodule.ne_bot_iff _).mpr ⟨_, (f ⟨T,hm⟩).property, fun hz => hn ?_⟩
  have he : f ⟨T,hm⟩ = f 0 := (Subtype.ext hz).trans (map_zero f).symm
  exact congrArg Subtype.val (ParabolicPair.compactFrobenius_injective σ ν τ ht he)

private def supported (P : ParabolicPair R) (p : NormalizerLift.{u,v,w} B ω)
    (τ : R.maximalCompact →* Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ h : P.leviSubgroup = p.levi,
    let σ := (p.onLevi P h).restrictToZeroLevi P
    P.zeroLevi.IsIrreducibleDiscreteSeries σ ∧
      intertwiners σ.action P.zeroLevi.maximalCompact m (τ.comp P.zeroLeviCompactInclusion) ≠ ⊥

set_option maxHeartbeats 800000 in
private theorem supported_congr {p : NormalizerLift.{u,v,w} B ω}
    (h : P.splitPart = Q.splitPart) : supported P p τ → supported Q p τ := by
  cases P
  cases Q
  dsimp only at h
  subst_vars
  exact id

private theorem split_le (hm : P.leviSubgroup = Q.leviSubgroup) : P.splitPart ≤ Q.splitPart :=
  fun x hx => NormalizerSplit.maps_split (P := P) (Q := Q) (a := MulEquiv.refl G)
    (φ := LieEquiv.refl) (fun _ => rfl) (fun _ hz => hz)
    (fun _ => by rw [hm]; rfl) ⟨x,hx⟩

set_option maxHeartbeats 800000 in
private theorem discrete_of_elliptic {p : NormalizerLift.{u,v,w} B ω}
    (hp : p.IsElliptic P₀) (hP : P.leviSubgroup = p.levi) :
    P.zeroLevi.IsIrreducibleDiscreteSeries ((p.onLevi P hP).restrictToZeroLevi P) := by
  obtain ⟨Q, hQ, ν, _, _, _, hd, _, he, _⟩ := hp.2.2
  have h := hP.trans hQ.symm
  have heq := le_antisymm (split_le h) (split_le h.symm)
  have hd' := discrete_restriction (P := Q) (p.onLevi Q hQ) hd ν he
  cases P
  cases Q
  dsimp only at heq
  subst_vars
  exact hd'

set_option maxHeartbeats 1200000 in
private theorem finite_for_pair (P : ParabolicPair R) (hR : R.IsInnerType)
    (s : EllipticSection.{u,v,w,d,k} P₀ B ω I)
    (hf : ∀ σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup,
      {i | (s.rep i).val.HasRestriction P σ}.Finite)
    (τ : R.maximalCompact →* Matrix (Fin m) (Fin m) ℂ) :
    {i | supported P (s.rep i).val τ}.Finite := by
  classical
  rcases Set.eq_empty_or_nonempty {i | supported P (s.rep i).val τ} with hem | ⟨i,hi⟩
  · rw [hem]
    exact Set.finite_empty
  obtain ⟨h,hd,_⟩ := hi
  have hM := P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement hR)
  have hc := P.isCuspidal_of_zeroLevi_discreteSeries hM
    (fun [_] [_] => discreteSeriesExistence P.zeroLevi) hd
  obtain ⟨F,_,hF,hcover⟩ := fullDiscreteTypes.{d,u,w} P.zeroLevi
    (P.zeroLevi_hasCompactCartan_of_isCuspidal hc) m (τ.comp P.zeroLeviCompactInclusion)
  refine (hF.biUnion (fun σ _ => hf σ)).subset ?_
  rintro j ⟨hj,hdj,ht⟩
  obtain ⟨σ,hσ,U,hU⟩ := hcover (((s.rep j).val.onLevi P hj).restrictToZeroLevi P) ⟨hdj,ht⟩
  exact Set.mem_biUnion hσ ⟨hj,U,hU⟩

end EllipticCompact

open EllipticCompact

set_option maxHeartbeats 1600000 in
theorem ellipticCompact : EllipticCompactStatement.{u,v,w,d,k} := by
  classical
  intro 𝔸 _ _ _ _ _ G _ _ _ R P₀ X B δ θ hR he hs hp ω hw I s m τ ht
  by_cases hmin : P₀.IsMinimal
  · let V := {V | ∃ P : ParabolicPair R, P₀.leviSubgroup ≤ P.leviSubgroup ∧ P.splitPart = V}
    have hv : V.Finite := (semistandardSplits P₀ hmin).2.1
    let _ := hv.fintype
    choose P hP using (fun v : V => v.property)
    have hf (v : V) := finite_for_pair (P v) hR s
      (fun σ => (normalizerSplit P₀ (P v) B δ θ hR he hs hp).2 ω hw σ s) τ
    apply (Set.finite_iUnion hf).subset
    rintro i ⟨Q,hQ,ν,hi⟩
    have hell := (s.rep i).property.1
    obtain ⟨Q',hQ',_,hle,_⟩ := hell.2.2
    have hle' : P₀.leviSubgroup ≤ Q.leviSubgroup := hle.trans (hQ'.trans hQ.symm).le
    let v : V := ⟨Q.splitPart,Q,hle',rfl⟩
    have hh : supported Q (s.rep i).val τ := ⟨hQ,discrete_of_elliptic hell hQ,
      detected (P := Q) (σ := ((s.rep i).val.onLevi Q hQ).restrictToZeroLevi Q) (ν := ν) ht hi⟩
    exact Set.mem_iUnion.mpr ⟨v,supported_congr (P := Q) (Q := P v) (hP v).2.symm hh⟩
  · exact Set.finite_empty.subset fun i _ => False.elim (hmin (s.rep i).property.1.1)

end Langlands.Endoscopy.Archimedean

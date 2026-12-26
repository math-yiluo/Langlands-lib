import Langlands.Endoscopy.Archimedean.LiftInduction
import Langlands.Endoscopy.Archimedean.InductionTransportProof
import Langlands.Representation.RealReductive.ParabolicModularCharacter
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Normalized induction of a unitary lift and compatibility with phases -/

noncomputable section
open Langlands.RealReductive Langlands.LinearLieGroup Langlands.Shimura
open Filter Topology MeasureTheory.Measure

namespace Langlands.Endoscopy.Archimedean

universe d u v w

namespace NormalizerLift

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
  {P Q : ParabolicPair R} {ν : P.ComplexDual} {η : Q.ComplexDual}

/-- The split direction of a second parabolic with the same Levi lies in
that of the first, by the description as the split centre. -/
private theorem split_le (h : P.leviSubgroup = Q.leviSubgroup) : Q.splitPart ≤ P.splitPart := by
  intro X hX
  refine P.mem_splitPart X (Q.splitPart_le hX) (Q.dagger_eq X hX) ?_
  intro Y hY hcomm
  have hp : Y ∈ P.leviLie := ⟨hY, fun H hH => (hcomm H hH).symm⟩
  have hq : Y ∈ Q.leviLie := by
    apply Q.mem_leviGroup_lieAlgebra.mp
    apply Q.leviGroup.mem_lieAlgebra.mpr
    intro t
    obtain ⟨g, hg⟩ := P.leviGroup.mem_lieAlgebra.mp (P.mem_leviGroup_lieAlgebra.mpr hp) t
    exact ⟨Subgroup.inclusion h.le g, hg⟩
  exact (hq.2 X hX).symm.eq

/-- A continuous complex character is trivial on a subgroup contracted
by inner automorphisms. -/
theorem character_nilradical (hω : Continuous ω) {n : G} (hn : n ∈ P.nilradicalSubgroup) :
    ω n = 1 := by
  let a := R.exp P.regularLie
  have ha : R.toUnits a = P.regularUnit := R.toUnits_exp _
  let seq := fun m : ℕ => (a ^ m)⁻¹ * n * a ^ m
  have ht := (mem_contractionSubgroup.mp (P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup hn)).2
  simp only [MulAut.conj_apply, inv_inv] at ht
  have hs : Tendsto seq atTop (𝓝 1) := by
    rw [R.isEmbedding.tendsto_nhds_iff]
    simpa only [seq, Function.comp_def, map_mul, map_one, map_inv, map_pow, ha] using ht
  have hc := (hω.tendsto 1).comp hs
  have he : ω ∘ seq = fun _ => ω n := by
    funext m
    simp only [Function.comp_apply, seq, map_mul]
    rw [mul_comm _ (ω n), mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  rw [he, map_one] at hc
  exact tendsto_nhds_unique tendsto_const_nhds hc

private theorem inducing_iff {θ : G ≃* G}
    (hm : ∀ x, θ x ∈ Q.leviSubgroup ↔ x ∈ P.leviSubgroup)
    (hn : ∀ x, θ x ∈ Q.nilradicalSubgroup ↔ x ∈ P.nilradicalSubgroup) (s : G) :
    θ s ∈ Q.inducingSubgroup ↔ s ∈ P.inducingSubgroup := by
  constructor
  · intro hs
    obtain ⟨z, hz, n, hn', e⟩ := Q.exists_eq_mul_of_mem_inducingSubgroup hs
    obtain ⟨a, rfl⟩ := θ.surjective z
    obtain ⟨b, rfl⟩ := θ.surjective n
    rw [← map_mul] at e
    rw [← θ.injective e]
    exact P.inducingSubgroup.mul_mem (P.leviSubgroup_le_inducingSubgroup ((hm a).mp hz))
      (P.nilradicalSubgroup_le_inducingSubgroup ((hn b).mp hn'))
  · intro hs
    obtain ⟨z, hz, n, hn', rfl⟩ := P.exists_eq_mul_of_mem_inducingSubgroup hs
    rw [map_mul]
    exact Q.inducingSubgroup.mul_mem (Q.leviSubgroup_le_inducingSubgroup ((hm z).mpr hz))
      (Q.nilradicalSubgroup_le_inducingSubgroup ((hn n).mpr hn'))

private theorem rho_eq {θ : G ≃* G} (hc : Continuous θ) (hi : Continuous θ.symm)
    (h : ∀ x, θ x ∈ Q.inducingSubgroup ↔ x ∈ P.inducingSubgroup)
    (s : P.inducingSubgroup) (t : Q.inducingSubgroup) (he : θ s = t) :
    Q.rho (Q.splitCoord (Q.inducingLevi t)) = P.rho (P.splitCoord (P.inducingLevi s)) := by
  let e : P.inducingSubgroup ≃ₜ* Q.inducingSubgroup :=
    { toFun := fun g => ⟨θ g, (h _).mpr g.2⟩
      invFun := fun g => ⟨θ.symm g, (h _).mp (by rw [θ.apply_symm_apply]; exact g.2)⟩
      left_inv := fun g => Subtype.ext (θ.symm_apply_apply g)
      right_inv := fun g => Subtype.ext (θ.apply_symm_apply g)
      map_mul' := fun g k => Subtype.ext (map_mul θ (g : G) k)
      continuous_toFun := (hc.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hi.comp continuous_subtype_val).subtype_mk _ }
  have het : e s = t := Subtype.ext he
  have hd := Langlands.Aubert.General.modularCharacter_continuousMulEquiv e s
  rw [het] at hd
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  apply Real.exp_injective
  rw [← Q.modularCharacter_inducingSubgroup, ← P.modularCharacter_inducingSubgroup, hd]

private theorem inducing_action (σ : HilbertRepresentation.{u,w} P.leviSubgroup)
    (hs : ∀ Y x, σ.action (P.splitPartExp Y) x = Complex.exp (ν Y) • x)
    (s : P.inducingSubgroup) (x : σ.Space) :
    P.inducingRep (σ.restrictToZeroLevi P) ν s x =
      Complex.exp (P.rho (P.splitCoord (P.inducingLevi s)) : ℂ) • σ.action (P.inducingLevi s) x := by
  let i : P.zeroLeviSubgroup →* P.leviSubgroup := Subgroup.inclusion fun _ hm => hm.1
  have he (z : P.leviSubgroup) : i (P.zeroLeviPart z) * P.splitPartExp (P.splitCoord z) = z :=
    Subtype.ext (P.zeroLeviPart_mul_splitPartExp z)
  have ha (z : P.leviSubgroup) : σ.action z x =
      Complex.exp (ν (P.splitCoord z)) • σ.action (i (P.zeroLeviPart z)) x := by
    conv_lhs => rw [← he z, map_mul, mul_apply_eq_comp, hs, map_smul]
  change Complex.exp (ν (P.splitCoord (P.inducingLevi s)) +
      (P.rho (P.splitCoord (P.inducingLevi s)) : ℂ)) •
    σ.action (i (P.zeroLeviPart (P.inducingLevi s))) x = _
  conv_rhs => rw [ha]
  rw [Complex.exp_add, mul_comm, mul_smul]

variable (p : NormalizerLift.{u,v,w} B ω) (hP : P.leviSubgroup = p.levi) (hQ : Q.leviSubgroup = p.levi)

private theorem second_exponent (hν : ∀ Y, (ν Y).re = 0)
    (hs : ∀ Y x, (p.onLevi P hP).action (P.splitPartExp Y) x = Complex.exp (ν Y) • x) :
    ∃ η : Q.ComplexDual, (∀ Y, (η Y).re = 0) ∧ ∀ Y x,
      (p.onLevi Q hQ).action (Q.splitPartExp Y) x = Complex.exp (η Y) • x := by
  let j := Submodule.inclusion (split_le (P := P) (Q := Q) (hP.trans hQ.symm))
  let η : Q.ComplexDual := (show P.splitPart →ₗ[ℝ] ℂ from ν).comp j
  exact ⟨η, fun Y => hν (j Y), fun Y x => hs (j Y) x⟩

private theorem levi_intertwining (hω : Continuous ω)
    (hn : ∀ n, B.ad p.point n ∈ Q.nilradicalSubgroup ↔ n ∈ P.nilradicalSubgroup)
    (s : P.inducingSubgroup) (t : Q.inducingSubgroup) (he : B.ad p.point s = t)
    (x : p.rep.Space) :
    (p.onLevi Q hQ).action (Q.inducingLevi t) (p.op x) =
      ω s • p.op ((p.onLevi P hP).action (P.inducingLevi s) x) := by
  obtain ⟨z, hz, n, hn', hzn⟩ := P.exists_eq_mul_of_mem_inducingSubgroup s.2
  have hz' : B.ad p.point z ∈ Q.leviSubgroup := by
    rw [hQ, p.normalizes, ← hP]
    exact hz
  have hzt : B.ad p.point z * B.ad p.point n = (t : G) := by rw [← map_mul, hzn, he]
  have hlevi : B.ad p.point (P.inducingLevi s) = Q.inducingLevi t := by
    rw [P.inducingLevi_eq hz hn' hzn, Q.inducingLevi_eq hz' ((hn n).mpr hn') hzt]
  let m := Subgroup.inclusion hP.le (P.inducingLevi s)
  let l := Subgroup.inclusion hQ.le (Q.inducingLevi t)
  have hw : ω s = ω m := by
    change ω (s : G) = ω (P.inducingLevi s)
    rw [P.inducingLevi_eq hz hn' hzn, ← hzn, map_mul, character_nilradical hω hn', mul_one]
  rw [hw]
  exact p.intertwines m l hlevi x

private theorem has_transport_data (hω : UnitaryCharacter ω) (hc : Continuous (B.ad p.point))
    (hi : Continuous (B.ad p.point).symm)
    (hn : ∀ n, B.ad p.point n ∈ Q.nilradicalSubgroup ↔ n ∈ P.nilradicalSubgroup)
    (hs : ∀ Y x, (p.onLevi P hP).action (P.splitPartExp Y) x = Complex.exp (ν Y) • x)
    (ht : ∀ Y x, (p.onLevi Q hQ).action (Q.splitPartExp Y) x = Complex.exp (η Y) • x) :
    ∃ A : p.Transport P hP ν Q hQ η, ∀ x, A.op x = p.op x := by
  have hm (x : G) : B.ad p.point x ∈ Q.leviSubgroup ↔ x ∈ P.leviSubgroup := by
    rw [hQ, hP, p.normalizes]
  have h := inducing_iff hm hn
  refine ⟨⟨hc, hi, hω, h, p.op, ?_⟩, fun _ => rfl⟩
  intro s t he x
  have hs' := inducing_action (p.onLevi P hP) hs s x
  have ht' := inducing_action (p.onLevi Q hQ) ht t (p.op x)
  have h₁ := p.levi_intertwining hP hQ hω.1 hn s t he x
  have h₂ := rho_eq hc hi h s t he
  refine ht'.trans ?_
  rw [h₂, h₁]
  have h₃ := congrArg (fun y => ω s • p.op y) hs'
  refine Eq.trans ?_ h₃.symm
  have hcomm (b : ℂ) (y : p.rep.Space) : b • ω s • p.op y = ω s • p.op (b • y) := by
    rw [map_smul, smul_comm]
  exact hcomm _ ((p.onLevi P hP).action (P.inducingLevi s) x)

private theorem transport_data_ext {A A' : p.Transport P hP ν Q hQ η}
    (he : ∀ x, A.op x = A'.op x) : A = A' := by
  have hop : A.op = A'.op := DFunLike.ext _ _ he
  cases A
  cases A'
  cases hop
  rfl

omit [IsTopologicalGroup G] in
private theorem twisted_ext {ρ : HilbertRepresentation.{u,w} G} {δ : X}
    {T T' : TwistedIntertwiner B ω ρ δ} (he : ∀ x, T.op x = T'.op x) : T = T' := by
  have hop : T.op = T'.op := ContinuousLinearMap.ext he
  cases T
  cases T'
  cases hop
  rfl

variable {p hP hQ}
  {J : (p.inducedRep Q hQ η).Space ≃ₗᵢ[ℂ] (p.inducedRep P hP ν).Space}
  {T T' : TwistedIntertwiner B ω (p.inducedRep P hP ν) p.point}

theorem IsInduced.unique (h : p.IsInduced P hP ν Q hQ η J T)
    (h' : p.IsInduced P hP ν Q hQ η J T') : T = T' := by
  obtain ⟨A, ha, U, hu, he⟩ := h
  obtain ⟨A', ha', U', hu', he'⟩ := h'
  have hA : A = A' := p.transport_data_ext hP hQ (fun x => (ha x).trans (ha' x).symm)
  subst A'
  have hU := A.unique_transport hu hu'
  subst U'
  exact twisted_ext (fun x => (he x).trans (he' x).symm)

theorem IsInduced.phase (h : p.IsInduced P hP ν Q hQ η J T) (z : Circle) :
    (p.phase z).IsInduced P hP ν Q hQ η J (T.phase z) := by
  obtain ⟨A, ha, U, hu, he⟩ := h
  let A' : p.Transport P hP ν Q hQ η :=
    { A with
      op := A.op.trans (rotation z)
      intertwines := by
        intro s t e x
        change Q.inducingRep (p.zeroLeviRep Q hQ) η t ((z : ℂ) • A.op x) =
          ω s • (z : ℂ) • A.op (P.inducingRep (p.zeroLeviRep P hP) ν s x)
        rw [map_smul, A.intertwines s t e, smul_comm] }
  let V := U.trans (rotation z)
  have hV : A'.IsTransport V := by
    obtain ⟨c, hc, hv⟩ := hu
    refine ⟨c, hc, fun F => ?_⟩
    obtain ⟨D, hd, hu⟩ := hv F
    refine ⟨(z : ℂ) • D, fun x => ?_, ?_⟩
    · change (z : ℂ) • D.val (B.ad p.point x) = ω x⁻¹ • (z : ℂ) • A.op (F.val x)
      rw [hd, smul_comm]
    · change (z : ℂ) • U _ = _
      rw [hu, map_smul, smul_comm]
  refine ⟨A', fun x => ?_, V, hV, fun x => ?_⟩
  · exact congrArg (fun y : p.rep.Space => (z : ℂ) • y) (ha x)
  · have hz := congrArg (fun y : (p.inducedRep P hP ν).Space => (z : ℂ) • y) (he x)
    exact hz.trans (J.map_smul (z : ℂ) (U x)).symm

end NormalizerLift

theorem liftInduction : LiftInductionStatement.{d,u,v,w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R X B ω p P hP ν Q hQ hω hc hi hn hu hν hs
  obtain ⟨η, hη, ht⟩ := p.second_exponent hP hQ hν hs
  obtain ⟨A, ha⟩ := p.has_transport_data hP hQ hω hc hi hn hs ht
  have hσ : (p.zeroLeviRep P hP).IsUnitary :=
    fun m => hu (Subgroup.inclusion hP.le ⟨m, m.2.1⟩)
  have hτ : (p.zeroLeviRep Q hQ).IsUnitary :=
    fun m => hu (Subgroup.inclusion hQ.le ⟨m, m.2.1⟩)
  have h := inductionTransport P (p.zeroLeviRep P hP) ν Q (p.zeroLeviRep Q hQ) η X B
    p.point ω A hσ hν hτ hη
  refine ⟨η, hη, ht, ⟨A, ha, h.1⟩, fun J hJ => ?_⟩
  obtain ⟨U, hU, _⟩ := h.1
  obtain ⟨T, hT⟩ := (h.2 U hU).2 J hJ
  have ht' : p.IsInduced P hP ν Q hQ η J T := ⟨A, ha, U, hU, hT⟩
  exact ⟨⟨T, ht', fun _ he => he.unique ht'⟩, fun _ he z => he.phase z⟩

end Langlands.Endoscopy.Archimedean

import Langlands.Stabilization.Local.WeightedPadic.InductionExtension
import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationSpan
import Langlands.Stabilization.Local.WeightedPadic.TraceOrbitTwist
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Batteries.Tactic.OpenPrivate

/-! # Extending the induction identity across the ordinary diagonal blocks -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis BaseChange
open HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
open private Generation.Diagonal.normalize Generation.Diagonal.cofinal from
  Langlands.Stabilization.Local.WeightedPadic.InductionGenerationSpan
open private TraceOrbitReduction.multiply TraceOrbitReduction.traceAt_apply from
  Langlands.Stabilization.Local.WeightedPadic.TraceOrbitTwist

universe u
namespace Extension

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}
  {E : Type} [AddCommGroup E] [Module ℝ E] {Γ : AddSubgroup E}
  {Q : SourceLevi M N} {d : Weighted.HeightImage N.α ≃+ Γ}
  {τ : TemperedOmega.{u} N}
  {R : ∀ s, sections Q d τ 0 ≃ₗ[ℂ] sections Q d τ s}
  {P : InducedAction Γ (rationalPoints M.G) (sections Q d τ 0)}

private theorem lift {σ : TemperedOmega.{u} N}
    {S : ∀ s, sections Q d σ 0 ≃ₗ[ℂ] sections Q d σ s}
    {D : InducedAction Γ (rationalPoints M.G) (sections Q d σ 0)}
    (hP : Induces Q d τ R P) (hD : Induces Q d σ S D)
    (j : τ.π.representation.IntertwiningMap σ.π.representation) (s : RealTorus Γ) :
    ∃ J : (P.ρ s).IntertwiningMap (D.ρ s),
      ∀ f x, (S s (J f)).val x = j ((R s f).val x) := by
  let A : sections Q d τ s →ₗ[ℂ] sections Q d σ s := {
    toFun := fun f => ⟨fun x => j (f.val x), f.property.1.comp j, by
      intro m a x
      dsimp only
      rw [f.property.2 m a x, map_smul, j.isIntertwining]⟩
    map_add' := by intros; apply Subtype.ext; funext x; exact map_add j _ _
    map_smul' := by intros; apply Subtype.ext; funext x; exact map_smul j _ _ }
  let T := (S s).symm.toLinearMap ∘ₗ A ∘ₗ (R s).toLinearMap
  have hT (f) (x) : (S s (T f)).val x = j ((R s f).val x) := by
    change (S s ((S s).symm (A (R s f)))).val x = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨⟨T, ?_⟩, hT⟩
  intro g
  apply LinearMap.ext
  intro f
  apply (S s).injective
  apply Subtype.ext
  funext x
  change (S s (T (P.ρ s g f))).val x = (S s (D.ρ s g (T f))).val x
  rw [hT, hP.1, hD.1, hT]

private theorem origin (hP : Induces Q d τ R P) (s : RealTorus Γ)
    (f : sections Q d τ 0) (x : rationalPoints M.G) :
    (R s (P.origin s f)).val ((rationalTwist M.α).right (Q.L.chart.j 1) x) =
      ((M.D.ω x : ℂ) * (Q.L.chart.root 1 : ℂ) *
        phase (d ((Weighted.twistedHeight N.α).height 1)) s) • τ.A ((R s f).val x) := by
  simpa only [map_one, Module.End.one_apply] using hP.2 s 1 f _ 1 x (mul_one _)

private theorem traceAt (τ : TemperedOmega.{u} N) (d : Weighted.HeightImage N.α ≃+ Γ)
    (s : RealTorus Γ) : τ.traceAt d s = (TraceOrbitReduction.multiply d s).dualMap τ.trace := by
  exact LinearMap.ext (TraceOrbitReduction.traceAt_apply d τ s)

private theorem dichotomy (τ : TemperedOmega.{u} N)
    (B : SmoothRep.{0,0,u} ℂ (rationalPoints N.G)) (hi : B.IsIrreducible)
    (j : B.representation.IntertwiningMap τ.π.representation)
    (q : τ.π.representation.IntertwiningMap B.representation) :
    (∀ v, q (τ.A (j v)) = 0) ∨
    ∃ A : B ≃ₗ[ℂ] B, (∀ v, q (τ.A (j v)) = A v) ∧
      ∀ g v, B.representation (rationalPoints.mapEquiv N.α g) (A v) =
        (N.D.ω g : ℂ) • A (B.representation g v) := by
  let θ := rationalPoints.mapEquiv N.α
  let T : (twist N.D.ω B.representation).IntertwiningMap
      (B.representation.comp θ.toMonoidHom) :=
    ⟨q.toLinearMap ∘ₗ τ.A.toLinearMap ∘ₗ j.toLinearMap, fun g => by
      apply LinearMap.ext
      intro v
      change q (τ.A (j ((N.D.ω g : ℂ) • B.representation g v))) =
        B.representation (θ g) (q (τ.A (j v)))
      rw [map_smul, j.isIntertwining, map_smul, ← τ.intertwines, q.isIntertwining]⟩
  let := (isIrreducible_twist_iff N.D.ω B.representation).mpr hi
  let := Induction.isIrreducible_comp_of_surjective B.representation θ.toMonoidHom θ.surjective hi
  rcases Representation.IsIrreducible.bijective_or_eq_zero T with h | h
  · refine Or.inr ⟨(T.ofBijective h).toLinearEquiv, fun _ => rfl, ?_⟩
    intro g v
    have e := LinearMap.congr_fun (T.isIntertwining' g) v
    change T ((N.D.ω g : ℂ) • B.representation g v) = B.representation (θ g) (T v) at e
    rw [map_smul] at e
    exact e.symm
  · left
    intro v
    change T v = _
    rw [h]
    rfl

private theorem dist_zero (X : SourceSpace F)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (rationalPoints X.G) V)
    (hπ : IsAdmissible π) : twistedDistribution X.D.dg π hπ 0 = 0 := by
  simpa only [zero_smul] using twistedDistribution_smul X.D.dg π hπ 0 0

private theorem factor_range {G : Type} [Group G] [TopologicalSpace G]
    {V : Type u} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsAdmissible ρ) (T : ρ.IntertwiningMap ρ) (A : Module.End ℂ V)
    (h : ∀ g, T (A (T g)) = 0) :
    ∃ (W : SmoothRep.{0,0,u} ℂ G) (_ : IsAdmissible W.representation)
      (J : W.representation.IntertwiningMap ρ) (p : ρ.IntertwiningMap W.representation),
      (∀ f, J (p f) = T f) ∧ p.toLinearMap ∘ₗ A ∘ₗ J.toLinearMap = 0 := by
  let U : Subrepresentation ρ := Representation.IntertwiningMap.range ρ ρ T
  let J : U.toRepresentation.IntertwiningMap ρ :=
    ⟨U.toSubmodule.subtype, fun _ => rfl⟩
  let p : ρ.IntertwiningMap U.toRepresentation :=
    ⟨T.toLinearMap.rangeRestrict, fun g => by
      apply LinearMap.ext
      intro f
      exact Subtype.ext (LinearMap.congr_fun (T.isIntertwining' g) f)⟩
  have hW : IsAdmissible U.toRepresentation := isAdmissible_of_injective J Subtype.val_injective hρ
  refine ⟨SmoothRep.of U.toRepresentation hW.1, hW, J, p, fun _ => rfl, ?_⟩
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change T (A (J f)) = 0
  obtain ⟨g, hg⟩ : ∃ g, T g = J f := f.property
  rw [← hg, h]

private theorem factor_zero (hP : Induces Q d τ R P) (s : RealTorus Γ)
    (B : SmoothRep.{0,0,u} ℂ (rationalPoints N.G))
    (j : B.representation.IntertwiningMap τ.π.representation)
    (q : τ.π.representation.IntertwiningMap B.representation)
    (hz : ∀ v, q (τ.A (j v)) = 0) :
    ∃ (W : SmoothRep.{0,0,u} ℂ (rationalPoints M.G)) (_ : IsAdmissible W.representation)
      (J : W.representation.IntertwiningMap (P.ρ s))
      (p : (P.ρ s).IntertwiningMap W.representation),
      (∀ f x, (R s (J (p f))).val x = j (q ((R s f).val x))) ∧
      p.toLinearMap ∘ₗ P.origin s ∘ₗ J.toLinearMap = 0 := by
  obtain ⟨T, hT⟩ := lift.{u} (τ := τ) (σ := τ) hP hP (j.comp q) s
  suffices h : ∀ g, T (P.origin s (T g)) = 0 by
    obtain ⟨W, hW, J, p, e, hp⟩ := factor_range _ (P.admissible s) T (P.origin s) h
    refine ⟨W, hW, J, p, ?_, hp⟩
    intro f x
    rw [e]
    exact hT f x
  intro g
  apply (R s).injective
  rw [map_zero]
  apply Subtype.ext
  funext x
  obtain ⟨y, rfl⟩ := ((rationalTwist M.α).right_bijective (Q.L.chart.j 1)).2 x
  have he (v) (z) : (R s (T v)).val z = j (q ((R s v).val z)) := hT v z
  rw [he, origin hP, he, map_smul, hz, smul_zero, map_zero]
  rfl

private theorem block [CharZero F] (hM : AdmissibleCharacter M) (hN : AdmissibleCharacter N)
    {I : Dist N →ₗ[ℂ] Dist M} (hI : IsInduction.{u} Q I) (hd : FullLattice Γ)
    (hP : Induces Q d τ R P) (s : RealTorus Γ)
    (B : SmoothRep.{0,0,u} ℂ (rationalPoints N.G)) (hB : IsAdmissible B.representation)
    (hi : B.IsIrreducible) (j : B.representation.IntertwiningMap τ.π.representation)
    (hj : Function.Injective j) (q : τ.π.representation.IntertwiningMap B.representation) :
    ∃ (W : SmoothRep.{0,0,u} ℂ (rationalPoints M.G)) (hW : IsAdmissible W.representation)
      (J : W.representation.IntertwiningMap (P.ρ s))
      (p : (P.ρ s).IntertwiningMap W.representation),
      (∀ f x, (R s (J (p f))).val x = j (q ((R s f).val x))) ∧
      I ((TraceOrbitReduction.multiply d s).dualMap (twistedDistribution N.D.dg B.representation hB
          (q.toLinearMap ∘ₗ τ.A.toLinearMap ∘ₗ j.toLinearMap))) =
        twistedDistribution M.D.dg W.representation hW
          (p.toLinearMap ∘ₗ P.origin s ∘ₗ J.toLinearMap) := by
  rcases dichotomy τ B hi j q with hz | ⟨A, he, hA⟩
  · obtain ⟨W, hW, J, p, hJ, hp⟩ := factor_zero hP s B j q hz
    refine ⟨W, hW, J, p, hJ, ?_⟩
    have e : q.toLinearMap ∘ₗ τ.A.toLinearMap ∘ₗ j.toLinearMap = 0 := LinearMap.ext hz
    rw [e, hp, dist_zero N, dist_zero M, map_zero, map_zero]
  obtain ⟨b, _⟩ := τ.unitary
  obtain ⟨c, hc⟩ := Generation.Diagonal.normalize hB hi (b.comap j hj)
    (rationalPoints.mapEquiv N.α) N.D.ω hN.1 A hA
  let σ : TemperedOmega.{u} N := {
    π := B
    admissible := hB
    length := SmoothRep.hasFiniteLength_of_isIrreducible hi
    A := c • A
    intertwines := by
      intro g v
      rw [LinearEquiv.smul_apply, LinearEquiv.smul_apply, map_smul, hA, smul_comm]
    unitary := ⟨b.comap j hj, hc⟩
    tempered := by
      intro U V i p hinj hp hV
      exact τ.tempered U V (j.comp i) p (hj.comp hinj) hp hV }
  have hiσ := twistedInduction.{u,0,0} Q d σ hM hd
  obtain ⟨S, hS, _⟩ := hiσ.1
  obtain ⟨D, hD, _⟩ := (hiσ.2 S hS).1
  obtain ⟨J, hJ⟩ := lift hD hP j s
  obtain ⟨p, hp⟩ := lift hP hD q s
  refine ⟨SmoothRep.of (D.ρ s) (D.admissible s).1, D.admissible s, J, p, ?_, ?_⟩
  · intro f x
    rw [hJ, hp]
  have ho : D.origin s = (c : ℂ) • (p.toLinearMap ∘ₗ P.origin s ∘ₗ J.toLinearMap) := by
    apply LinearMap.ext
    intro f
    apply (S s).injective
    apply Subtype.ext
    funext x
    obtain ⟨y, rfl⟩ := ((rationalTwist M.α).right_bijective (Q.L.chart.j 1)).2 x
    change (S s (D.origin s f)).val _ = (S s ((c : ℂ) • p (P.origin s (J f)))).val _
    rw [origin hD, map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, hp, origin hP, hJ,
      map_smul, he, smul_comm]
    rfl
  have ht := hI d hd σ hi S D hS hD s
  rw [traceAt, inducingTrace, ho, twistedDistribution_smul] at ht
  have hσ : σ.trace = (c : ℂ) • twistedDistribution N.D.dg B.representation hB
      (q.toLinearMap ∘ₗ τ.A.toLinearMap ∘ₗ j.toLinearMap) := by
    rw [show q.toLinearMap ∘ₗ τ.A.toLinearMap ∘ₗ j.toLinearMap = A.toLinearMap from
      LinearMap.ext he]
    exact twistedDistribution_smul N.D.dg B.representation hB (c : ℂ) A.toLinearMap
  rw [hσ, map_smul, map_smul] at ht
  exact smul_right_injective (Dist M) c.ne_zero ht

end Extension

/-- Induction on distributions has the same formula for reducible tempered pairs. -/
theorem inductionExtension : InductionExtensionStatement.{u} := by
  intro F _ _ _ _ _ M N hM hN Q I hI E _ _ Γ d hd τ R P _ hP s
  obtain ⟨b, _⟩ := τ.unitary
  let : IsNoetherian (MonoidAlgebra ℂ (rationalPoints N.G)) τ.π.representation.asModule :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp τ.length).1
  let : IsSemisimpleModule (MonoidAlgebra ℂ (rationalPoints N.G)) τ.π.representation.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
      (admissibleUnitarySemisimplicity _ (Generation.Diagonal.cofinal _) _ _ τ.admissible ⟨b⟩)
  obtain ⟨n, S, q, hS, hsum⟩ := exists_irreducible_diagonal_resolution τ.π.representation
  let π (i : Fin n) := (S i).toRepresentation
  let j (i : Fin n) : (π i).IntertwiningMap τ.π.representation :=
    ⟨(S i).toSubmodule.subtype, fun _ => rfl⟩
  have hπ (i : Fin n) : IsAdmissible (π i) :=
    isAdmissible_of_injective (j i) Subtype.val_injective τ.admissible
  have hb (i : Fin n) := Extension.block hM hN hI hd hP s (SmoothRep.of (π i) (hπ i).1)
    (hπ i) (FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom _ (hS i))
    (j i) Subtype.val_injective (q i)
  choose W hW J p hJ hp using hb
  have hres : ∑ i, (J i).toLinearMap ∘ₗ (p i).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro f
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    apply (R s).injective
    rw [map_sum]
    apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    have e := LinearMap.congr_fun hsum ((R s f).val x)
    rw [LinearMap.sum_apply, LinearMap.id_apply] at e
    refine Eq.trans ?_ e
    exact Finset.sum_congr rfl fun i _ => hJ i f x
  rw [Extension.traceAt, TemperedOmega.trace, inducingTrace,
    twistedDistribution_eq_sum_diagonal N.D.dg _ τ.admissible π hπ j q hsum,
    twistedDistribution_eq_sum_diagonal M.D.dg _ (P.admissible s)
      (fun i => (W i).representation) hW J p hres, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => hp i

end Langlands.Stabilization.Local.WeightedPadic.TraceImage

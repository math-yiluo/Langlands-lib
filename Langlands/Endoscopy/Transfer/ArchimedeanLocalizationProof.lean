import Langlands.Endoscopy.Transfer.ArchimedeanLocalization
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Set MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer
open GeometricTransfer.ArchIntegrals Langlands.Endoscopy.Transfer.Archimedean.Localization
open scoped SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

section Patch
variable {Q : Type w} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

private theorem bump {t : Q} {U : Set Q} (hU : U ∈ 𝓝 t) :
    ∃ m : Q → ℂ, ContMDiff 𝓘(ℝ, Q) 𝓘(ℝ, ℂ) ∞ m ∧
      (∀ᶠ x in 𝓝 t, m x = 1) ∧ tsupport m ⊆ U := by
  obtain ⟨V, hV, hc, hsub⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨b, hb, hz, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, Q) (n := ⊤) (isClosed_singleton (x := t))
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hV))
  refine ⟨fun x => (b x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp b.contMDiff, ?_, ?_⟩
  · filter_upwards [hb.filter_mono (nhds_le_nhdsSet (mem_singleton t))] with x hx
    rw [hx, Complex.ofReal_one]
  · refine (closure_minimal ?_ hc).trans hsub
    intro x hx
    by_contra h
    exact hx (by simp [hz x h])

private theorem patch {Idx : Type*} {A : Type*} [AddCommGroup A] [Module ℂ A]
    (r : Idx → Q) (L : Idx → A →ₗ[ℂ] ℂ)
    (mul : ∀ (m : Q → ℂ), ContMDiff 𝓘(ℝ, Q) 𝓘(ℝ, ℂ) ∞ m → ∀ a : A,
      ∃ b : A, ∀ i, L i b = m (r i) * L i a)
    (w : Idx → ℂ) (K : Set Q) (hc : IsCompact K) (hs : ∀ i, w i ≠ 0 → r i ∈ K)
    (h : ∀ t, ∃ a : A, ∀ᶠ i in comap r (𝓝 t), L i a = w i) :
    ∃ a : A, ∀ i, L i a = w i := by
  let P := fun s : Set Q => ∃ m : Q → ℂ, ContMDiff 𝓘(ℝ, Q) 𝓘(ℝ, ℂ) ∞ m ∧
    (∀ x ∈ s, m x = 1) ∧ ∃ a : A, ∀ i, L i a = m (r i) * w i
  have cover : P K := by
    refine hc.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨fun _ => 0, contMDiff_const, by simp, 0, by simp⟩
    · rintro s t hst ⟨m, hm, he, a, ha⟩
      exact ⟨m, hm, fun x hx => he x (hst hx), a, ha⟩
    · rintro s t ⟨m, hm, he, a, ha⟩ ⟨n, hn, hf, b, hb⟩
      have hd : ContMDiff 𝓘(ℝ, Q) 𝓘(ℝ, ℂ) ∞ (fun x => 1 - m x) :=
        contMDiff_const.sub hm
      obtain ⟨c, hc⟩ := mul _ hd b
      refine ⟨fun x => m x + (1 - m x) * n x,
        hm.add (contDiff_mul.contMDiff.comp (hd.prodMk_space hn)), ?_, a + c, ?_⟩
      · rintro x (hx|hx)
        · simp [he x hx]
        · simp [hf x hx]
      · intro i
        rw [map_add, ha, hc, hb, add_mul, mul_assoc]
    · intro t _
      obtain ⟨a, ha⟩ := h t
      obtain ⟨U, hU, he⟩ := mem_comap.mp ha
      obtain ⟨m, hm, h1, h0⟩ := bump hU
      obtain ⟨b, hb⟩ := mul _ hm a
      refine ⟨{x | m x = 1}, mem_nhdsWithin_of_mem_nhds h1, m, hm, fun _ hx => hx, b, ?_⟩
      intro i
      rw [hb]
      by_cases hi : m (r i) = 0
      · simp [hi]
      exact congrArg (m (r i) * ·) (he (show i ∈ r ⁻¹' U from h0 (subset_tsupport m hi)))
  obtain ⟨m, _, he, a, ha⟩ := cover
  refine ⟨a, fun i => ?_⟩
  rw [ha]
  by_cases hi : w i = 0
  · simp [hi]
  rw [he _ (hs i hi), one_mul]
end Patch

private theorem orbitScale {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] {dg : Measure A}
    (θ : A ≃* A) (p : A) (m : OrbitMeasure dg ((TwistedSpace.ofAut θ).centralizer p))
    (χ : A →* ℂˣ) (f g : A → ℂ) (c : ℂ)
    (he : ∀ x, f ((TwistedSpace.ofAut θ).conj x p) = c * g ((TwistedSpace.ofAut θ).conj x p)) :
    twistedOrbitalIntegral θ p m χ f = c * twistedOrbitalIntegral θ p m χ g := by
  unfold twistedOrbitalIntegral orbital
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  induction q using Quotient.inductionOn with
  | _ x =>
    unfold weightedOrbit
    split
    · change (χ x : ℂ) * f ((TwistedSpace.ofAut θ).conj x p) =
        c * ((χ x : ℂ) * g ((TwistedSpace.ofAut θ).conj x p))
      rw [he, mul_left_comm]
    · exact (mul_zero c).symm

section Data
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {N : NormData α θ} {E : Auxiliary θ φ}
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [ChartedSpace W (rationalPoints J)]
  {P : Type v} {Q : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  (C : Parameters N E V W P Q) (D : SourceData α) (S : StableData E)
  (b : N.Pairs E → ℂˣ) (R : ∀ δ : N.rows E, N.Representatives E δ.val)
  (T : ∀ δ : N.rows E, StableRepresentatives φ δ.val)

private abbrev label (δ : N.rows E) := C.tgt (E.project δ.val.val)

omit [IsAffineHom J.X.hom] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom] in
private theorem along (δ : N.rows E) (p : Regular φ) (hp : p ∈ (T δ).reps) (x : rationalPoints J) :
    C.tgt (E.project ((rationalTwist φ).conj x p.val)) = label C δ := by
  rw [E.project_conj, C.invariant_tgt, C.stable_tgt _ _ ((T δ).stable p hp)]

omit [IsAffineHom J.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem multiply (m : Q → ℂ) (hm : ContMDiff 𝓘(ℝ, Q) 𝓘(ℝ, ℂ) ∞ m)
    (g : auxiliaryTests S W) :
    ∃ h : auxiliaryTests S W, ∀ δ : N.rows E, stableOrbitalIntegral S δ.val (T δ) h =
      m (label C δ) * stableOrbitalIntegral S δ.val (T δ) g := by
  let h : rationalPoints J → ℂ := fun x => m (C.tgt (E.project x)) * g.val x
  have hh : h ∈ auxiliaryTests S W := by
    refine ⟨contDiff_mul.contMDiff.comp ((hm.comp C.smooth_tgt).prodMk_space g.property.1), ?_, ?_⟩
    · intro c x
      have he : E.project (E.includeCenter c) = 1 := by
        change E.includeCenter c ∈ E.project.ker
        rw [E.project_ker]
        exact ⟨c, rfl⟩
      dsimp only [h]
      rw [map_mul, he, one_mul, g.property.2.1, mul_left_comm]
    · obtain ⟨K, hK, hs⟩ := g.property.2.2
      exact ⟨K, hK, fun x hx => hs x (right_ne_zero_of_mul hx)⟩
  refine ⟨⟨h, hh⟩, fun δ => ?_⟩
  rw [stableOrbitalIntegral, stableOrbitalIntegral, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => orbitScale _ _ _ _ _ _ _ fun x => ?_
  change m (C.tgt (E.project ((rationalTwist φ).conj x p.val))) * _ = _
  rw [along C T δ p hp]

private theorem boundedOfMatch (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))
    (g : auxiliaryTests S W) (hg : Matches N D S b f g)
    (T : ∀ δ : N.rows E, StableRepresentatives φ δ.val) : Bounded C D b R f := by
  obtain ⟨K, hK, hs⟩ := g.property.2.2
  refine ⟨C.tgt '' K, hK.image C.continuous_tgt, fun δ hδ => ?_⟩
  rw [← (hg.2 δ).2.2 (R δ) (T δ)] at hδ
  by_contra h
  apply hδ
  apply Finset.sum_eq_zero
  intro p hp
  refine (orbitScale _ _ _ _ _ g.val 0 ?_).trans (zero_mul _)
  intro x
  rw [zero_mul]
  by_contra hn
  exact h ⟨_, hs _ hn, along C T δ p hp x⟩

private theorem boundedOfSource (hc : CompactOver C)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) : Bounded C D b R f := by
  obtain ⟨K, hK, hs⟩ := hc _ (f.hasCompactSupport.image C.smooth_src.continuous)
  refine ⟨K, hK, fun δ hδ => ?_⟩
  by_contra h
  apply hδ
  apply Finset.sum_eq_zero
  intro p hp
  apply mul_eq_zero_of_right
  refine (orbitScale _ _ _ _ _ f.val 0 ?_).trans (zero_mul _)
  intro x
  rw [zero_mul]
  by_contra hn
  exact h (hs δ p ((R δ).classes.mem ⟨p, hp⟩)
    ⟨_, subset_tsupport _ hn, C.invariant_src p x⟩)

private theorem localize [FiniteDimensional ℝ P] (t : Q) (U : Set P) (hU : U ∈ 𝓝 (C.norm t))
    (h : ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
      tsupport f.val ⊆ C.src ⁻¹' U → Germ C D S b R T t f)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) : Germ C D S b R T t f := by
  obtain ⟨m, hm, h1, h0⟩ := bump hU
  let k : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) :=
    ⟨fun x => m (C.src x) * f.val x,
      contDiff_mul.contMDiff.comp ((hm.comp C.smooth_src).prodMk_space f.property.1),
      f.property.2.mul_left⟩
  have hk : tsupport k.val ⊆ C.src ⁻¹' U := by
    refine (closure_minimal ?_ ((isClosed_tsupport m).preimage C.smooth_src.continuous)).trans
      (preimage_mono h0)
    exact fun _ hx => subset_tsupport m (left_ne_zero_of_mul hx)
  obtain ⟨g, hg⟩ := h k hk
  refine ⟨g, ?_⟩
  have ht : Tendsto (label C) (comap (label C) (𝓝 t)) (𝓝 t) := tendsto_comap
  filter_upwards [hg, ((C.continuous_norm.tendsto t).comp ht).eventually h1] with δ he hδ
  refine he.trans (Finset.sum_congr rfl fun p hp => congrArg (rawFactor N b δ.val p * ·) ?_)
  refine (orbitScale _ _ _ _ _ f.val 1 ?_).trans (one_mul _)
  intro x
  change m (C.src ((rationalTwist α).conj x p.val)) * _ = _
  rw [C.invariant_src, C.norm_locus δ.val p ((R δ).classes.mem ⟨p, hp⟩)]
  rw [show m (C.norm (C.tgt (E.project δ.val.val))) = 1 from hδ]

end Data

/-- Compactly bounded germs patch, and the source can be cut off near the norm. -/
theorem localization : LocalizationStatement.{u,v,w} := by
  intro ho hm F _ G H J _ _ _ _ _ _ _ _ _ V W _ _ _ _ _ _ _ _ _ _ α θ φ N D E S b hb hd
    P Q _ _ _ _ _ _ C R T
  have hconv := (ho.2 H J W θ φ E S).1
  let L (δ : N.rows E) : auxiliaryTests S W →ₗ[ℂ] ℂ :=
    ∑ p ∈ (T δ).reps, integrateForms (S.orbit p).ν
      (restriction (rationalTwist φ) p.val 1 (auxiliaryTests S W)) (hconv p)
  have eval (δ : N.rows E) (g : auxiliaryTests S W) :
      L δ g = stableOrbitalIntegral S δ.val (T δ) g := by
    simp only [L, LinearMap.sum_apply]
    rfl
  have mul (m : Q → ℂ) (hs : ContMDiff 𝓘(ℝ, Q) 𝓘(ℝ, ℂ) ∞ m) (g : auxiliaryTests S W) :
      ∃ h : auxiliaryTests S W, ∀ δ, L δ h = m (label C δ) * L δ g := by
    simp_rw [eval]
    exact multiply C S T m hs g
  have cases (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
      (∃ g : auxiliaryTests S W, Matches N D S b f g) ↔
        Bounded C D b R f ∧ ∀ t, Germ C D S b R T t f := by
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨boundedOfMatch C D S b R f g hg T, fun _ => ⟨g,
        Eventually.of_forall fun δ => (hg.2 δ).2.2 (R δ) (T δ)⟩⟩
    · rintro ⟨⟨K, hK, hsup⟩, h⟩
      obtain ⟨g, hg⟩ := patch (label C) L mul (fun δ => transferSum N D b δ.val (R δ) f)
        K hK hsup (by simp_rw [eval]; exact h)
      refine ⟨g, hd, fun δ => ⟨⟨R δ⟩, ⟨T δ⟩, fun R' T' => ?_⟩⟩
      obtain ⟨hR, hT⟩ := ((hm G H J V W α θ φ N D E S).2.2.2.2 b hb hd f g).1
        δ (R δ) R' (T δ) T'
      exact hT.symm.trans ((eval δ g).symm.trans ((hg δ).trans hR))
  refine ⟨cases, fun hc => ⟨?_, ?_⟩⟩
  · intro h t
    exact ⟨univ, univ_mem, fun f _ => ((cases f).mp (h f)).2 t⟩
  · intro h f
    refine (cases f).mpr ⟨boundedOfSource C D b R hc f, fun t => ?_⟩
    obtain ⟨U, hU, hlocal⟩ := h t
    exact localize C D S b R T t U hU hlocal f

end Langlands.Endoscopy.Transfer.Archimedean

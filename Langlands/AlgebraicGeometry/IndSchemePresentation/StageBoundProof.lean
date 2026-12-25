import Langlands.AlgebraicGeometry.IndSchemePresentation.StageBound
import Langlands.AlgebraicGeometry.IndSchemeComponentsProof
import Mathlib.Data.Fintype.Pigeonhole

/-! # Detecting bounded families on a product of fields -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace Langlands.IndSchemePresentation
namespace StageBound

variable {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F)

private theorem thin {ι : Type*} [Finite ι] (f : ℕ → ι) :
    ∃ (φ : ℕ → ℕ) (j : ι), StrictMono φ ∧ ∀ i, f (φ i) = j := by
  obtain ⟨j, hj⟩ := Finite.exists_infinite_fiber f
  have h : (Set.ofPred (fun i => f i = j)).Infinite := Set.infinite_coe_iff.mp hj
  exact ⟨_, j, Nat.nth_strictMono h, Nat.nth_mem_of_infinite h⟩

private theorem lift_to_affine {X : Over (Spec (CommRingCat.of K))} [IsAffine X.left]
    (x : ℕ → ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ X)) :
    ∃ q : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K (ℕ → K))) ⟶ X,
      ∀ i, (algSpec (CommRingCat.of K)).map (sequenceEval K i).op ≫ q = x i := by
  have h : (algSpec (CommRingCat.of K)).essImage X := essImage_algSpec.mpr inferInstance
  let A := h.witness.unop
  let e : (algSpec (CommRingCat.of K)).obj (op A) ≅ X := h.getIso
  let g : ∀ _ : ℕ, A ⟶ CommAlgCat.of K K := fun i =>
    (algSpec.fullyFaithful.preimage (x i ≫ e.inv)).unop
  let p : A ⟶ CommAlgCat.of K (ℕ → K) :=
    CommAlgCat.ofHom (AlgHom.pi (A := fun _ : ℕ => K) (fun i => (g i).hom))
  refine ⟨(algSpec (CommRingCat.of K)).map p.op ≫ e.hom, fun i => ?_⟩
  have ep : (sequenceEval K i).op ≫ p.op = (g i).op := by
    apply Quiver.Hom.unop_inj
    ext a
    rfl
  have eg : (algSpec (CommRingCat.of K)).map (g i).op = x i ≫ e.inv :=
    algSpec.fullyFaithful.map_preimage _
  rw [← Category.assoc, ← (algSpec _).map_comp, ep, eg, Category.assoc, e.inv_hom_id,
    Category.comp_id]

private theorem interpolate (ft : P.FiniteType) (n : ℕ) : Interpolates F (P.stageRange n) := by
  classical
  intro x hx
  choose p hp using hx
  have : QuasiCompact (P.X n).hom := (ft n).2
  have : CompactSpace (P.X n).left := QuasiCompact.compactSpace_of_compactSpace (P.X n).hom
  let U := (P.X n).left.affineCover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun j => Set.range (U.f j))
    (fun j => (U.f j).isOpenEmbedding.isOpen_range) (fun z _ => Set.mem_iUnion.mpr (U.exists_eq z))
  have h (i : ℕ) : ∃ j : t, P.stageValue n (p i) ∈ Set.range (U.f j.val) := by
    obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (P.stageValue n (p i))))
    exact ⟨⟨j, hj⟩, h⟩
  choose f hf using h
  obtain ⟨φ, j, hφ, hj⟩ := thin f
  let Y := Over.mk (U.f j.val ≫ (P.X n).hom)
  let a : Y ⟶ P.X n := Over.homMk (U.f j.val) rfl
  have : IsAffine Y.left := inferInstanceAs (IsAffine ((P.X n).left.affineCover.X j.val))
  have : IsOpenImmersion a.left := inferInstanceAs (IsOpenImmersion (U.f j.val))
  have hl (i : ℕ) : ∃ q : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ Y,
      q ≫ a = p (φ i) := by
    have hr : Set.range (p (φ i)).left ⊆ Set.range a.left := by
      rintro _ ⟨z, rfl⟩
      rw [show z = IsLocalRing.closedPoint K from @Subsingleton.elim (PrimeSpectrum K) _ _ _]
      have hz := hf (φ i)
      rw [hj] at hz
      exact hz
    let q := IsOpenImmersion.lift _ _ hr
    have eq : q ≫ a.left = (p (φ i)).left := IsOpenImmersion.lift_fac _ _ _
    refine ⟨Over.homMk q ?_, Over.OverMorphism.ext eq⟩
    rw [← Over.w a, ← Category.assoc, eq, Over.w]
  choose q hq using hl
  obtain ⟨r, e⟩ := lift_to_affine q
  refine ⟨φ, P.points n _ (r ≫ a), hφ, ?_⟩
  intro i
  rw [P.natural, ← Category.assoc, e, hq, hp]

private theorem bound {T : Set (F.obj (CommAlgCat.of K K))} (h : Interpolates F T) :
    ∃ n, T ⊆ P.stageRange n := by
  by_contra! hn
  have e (n : ℕ) : ∃ z ∈ T, z ∉ P.stageRange n := Set.not_subset.mp (hn n)
  choose x hx he using e
  obtain ⟨φ, p, hφ, hp⟩ := h x hx
  obtain ⟨m, q, hq⟩ := P.exhaustive _ p
  have hm : Monotone P.stageRange := by
    apply monotone_nat_of_le_succ
    rintro i _ ⟨r, rfl⟩
    exact ⟨r ≫ P.step i, P.compatible _ _ _⟩
  apply he (φ m)
  rw [← hp, ← hq, P.natural]
  exact hm (hφ.id_le m) ⟨_, rfl⟩

private theorem finite (ft : P.FiniteType) (T : Set (F.obj (CommAlgCat.of K K))) :
    letI := P.geometricTopology
    (∃ n, T ⊆ P.stageRange n) →
      (∀ x ∈ T, ∀ y ∈ T, y ∈ connectedComponent x → y = x) → T.Finite := by
  let _ := P.geometricTopology
  rintro ⟨n, hn⟩ he
  let _ := P.stageTopology n
  have : LocallyOfFiniteType (P.X n).hom := (ft n).1
  have : QuasiCompact (P.X n).hom := (ft n).2
  have : IsNoetherian (P.X n).left := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (P.X n).hom
    __ := QuasiCompact.compactSpace_of_compactSpace (P.X n).hom }
  have hi : _root_.Topology.IsInducing (P.stageValue n) := ⟨rfl⟩
  have : NoetherianSpace (P.StagePoints n) := hi.noetherianSpace
  have hc : Continuous (P.points n (CommAlgCat.of K K)) :=
    continuous_iff_coinduced_le.mpr (le_iSup (fun i => TopologicalSpace.coinduced
      (P.points i (CommAlgCat.of K K)) (P.stageTopology i)) n)
  have hT : IsCompact T := by
    have e : T = P.points n (CommAlgCat.of K K) '' (P.points n (CommAlgCat.of K K) ⁻¹' T) :=
      (Set.image_preimage_eq_of_subset hn).symm
    rw [e]
    exact (NoetherianSpace.isCompact _).image hc
  obtain ⟨t, ht⟩ := hT.elim_finite_subcover (fun x : T => connectedComponent x.val)
    (fun x => (geometricComponents P ft x.val).1)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_connectedComponent⟩)
  apply (t.finite_toSet.image Subtype.val).subset
  intro y hy
  obtain ⟨x, hx, h⟩ := Set.mem_iUnion₂.mp (ht hy)
  exact ⟨x, hx, (he x.val x.property y hy h).symm⟩

end StageBound

/-- Boundedness can be checked on sequences, and component representatives
in a bounded family form a finite set. -/
theorem stageBound : StageBoundStatement.{u,v} := by
  intro K _ F P ft T
  refine ⟨⟨?_, StageBound.bound P⟩, StageBound.finite P ft T⟩
  rintro ⟨n, hn⟩ x hx
  exact StageBound.interpolate P ft n x (fun i => hn (hx i))

end Langlands.IndSchemePresentation

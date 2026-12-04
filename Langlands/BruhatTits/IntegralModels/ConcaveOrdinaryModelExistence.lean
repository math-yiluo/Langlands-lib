import Langlands.BruhatTits.IntegralModels.ConcaveModelCell
import Langlands.BruhatTits.IntegralModels.GeneratedSubgroupDilatation

/-! # Integral models at nonnegative ordinary concave depths

Given the residue step of the open-cell factorization, successive dilatations from the
depth-zero model realize the groups at the truncations `min (g a) n` of a concave function `g`,
and the cell factorization holds at every truncation.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false

namespace Langlands.BruhatTits.IntegralModels

/-- Truncating a nonnegative concave function at a nonnegative constant preserves
concavity. -/
private theorem isDepthConcave_truncate {k : Type u} [Field k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {i : S.toGrp ⟶ G} {g : characterLattice S → ℝ}
    (hg : KPApartmentData.IsDepthConcave (i := i) (fun b => DepthIndex.ord (g b)))
    (hnn : ∀ a ∈ relativeRoots i ∪ {0}, 0 ≤ g a) {c : ℝ} (hc : 0 ≤ c) :
    KPApartmentData.IsDepthConcave (i := i) (fun b => DepthIndex.ord (min (g b) c)) := by
  intro a ha b hb hab
  rw [DepthIndex.ord_add_ord, DepthIndex.ord_le_ord]
  by_cases ha' : g a ≤ c
  · rw [min_eq_left ha']
    by_cases hb' : g b ≤ c
    · rw [min_eq_left hb']
      have h := hg a ha b hb hab
      rw [DepthIndex.ord_add_ord, DepthIndex.ord_le_ord] at h
      exact (min_le_left _ _).trans h
    · rw [min_eq_right (le_of_not_ge hb')]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (hnn a ha))
  · rw [min_eq_right (le_of_not_ge ha')]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min (hnn b hb) hc))

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]

/-- **One residue step of the cell factorization.** For concave `d ≤ g ≤ d + 1` on `Φ ∪ {0}`
with `d` nonnegative there, the cell factorization at `d` and a smooth model of `G(K)_{x,d}`
give the cell factorization at `g`. -/
def CellFactorizationStep (B : MaximalUnramified.BuildingData F G)
    (hT : IsTorus B.centralizer.Z) (x : B.Apartment) : Prop :=
  ∀ d g : characterLattice B.S → ℝ,
    KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (d b)) →
    KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (g b)) →
    (∀ a ∈ relativeRoots B.i ∪ {0}, 0 ≤ d a) →
    (∀ a ∈ relativeRoots B.i ∪ {0}, d a ≤ g a) →
    (∀ a ∈ relativeRoots B.i ∪ {0}, g a ≤ d a + 1) →
    CellFactorizationAt B hT x d →
    ∀ M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) G, M.IsSmooth →
      M.integralPoints = B.depthMoyPrasad hT x (fun b => DepthIndex.ord (d b)) →
      CellFactorizationAt B hT x g

/-- The cell factorization depends only on the values on `Φ ∪ {0}`. -/
theorem cellFactorizationAt_congr (B : MaximalUnramified.BuildingData F G)
    (hT : IsTorus B.centralizer.Z) (x : B.Apartment) {g g' : characterLattice B.S → ℝ}
    (h : ∀ a ∈ relativeRoots B.i ∪ {0}, g a = g' a) (hg : CellFactorizationAt B hT x g) :
    CellFactorizationAt B hT x g' := by
  intro ν hν nneg npos aneg apos hanegi haneg haposi hapos u t v hu ht hv hprod
  have hP : B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g' b)) =
      B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)) :=
    B.depthMoyPrasad_congr hT x fun a ha => by rw [h a ha]
  rw [hP] at hprod
  obtain ⟨hu', ht', hv'⟩ :=
    hg ν hν nneg npos aneg apos hanegi haneg haposi hapos u t v hu ht hv hprod
  have hblock (a : relativeRoots B.i) :
      B.apartment.filtrationBlock x g a = B.apartment.filtrationBlock x g' a := by
    unfold KPApartmentData.filtrationBlock
    rw [h a (Or.inl a.2)]
    by_cases h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i
    · rw [h _ (Or.inl h2)]
    · rw [KPApartmentData.doubleFiltration_of_not_mem _ _ _ _ h2,
        KPApartmentData.doubleFiltration_of_not_mem _ _ _ _ h2]
  refine ⟨fun j => hblock (aneg j) ▸ hu' j, ?_, fun k => hblock (apos k) ▸ hv' k⟩
  rwa [← h 0 (Or.inr rfl)]

/-- The cell factorization holds at a function vanishing on `Φ ∪ {0}`: the depth-zero factors
are already in the blocks at depth zero. -/
theorem cellFactorizationAt_of_eq_zero (B : MaximalUnramified.BuildingData F G)
    (hT : IsTorus B.centralizer.Z) (x : B.Apartment) {g : characterLattice B.S → ℝ}
    (h : ∀ a ∈ relativeRoots B.i ∪ {0}, g a = 0) : CellFactorizationAt B hT x g := by
  intro ν hν nneg npos aneg apos hanegi haneg haposi hapos u t v hu ht hv _
  have hblock (a : relativeRoots B.i) {w : rationalPoints G}
      (hw : w ∈ B.apartment.filtration x a 0) : w ∈ B.apartment.filtrationBlock x g a := by
    rw [KPApartmentData.mem_filtrationBlock]
    exact ⟨w, by rw [h a (Or.inl a.2)]; exact hw, 1, Subgroup.one_mem _, mul_one w⟩
  refine ⟨fun j => hblock (aneg j) (hu j), ?_, fun k => hblock (apos k) (hv k)⟩
  rwa [h 0 (Or.inr rfl)]

set_option maxHeartbeats 3200000 in
/-- **Models and cell factorizations at the integer truncations.** Given the residue step,
for every `n` the group at the truncation `min (g a) n` of a nonnegative concave `g` is the
group of integral points of a smooth model, and the cell factorization holds there. Starting
with the smooth depth-zero model, each step dilates at the subgroup generated by the next
factor models; the cell factorization at the previous truncation gives the first congruence
subgroup inclusion that permits the dilatation, and the residue step gives the next cell
factorization. -/
theorem exists_smoothModel_and_cellFactorizationAt_truncate
    (B : MaximalUnramified.BuildingData F G) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (hstep : CellFactorizationStep B hT x) (g : characterLattice B.S → ℝ)
    (hg : KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (g b)))
    (hnn : ∀ a ∈ relativeRoots B.i, 0 ≤ g a) (n : ℕ) :
    (∃ M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) G, M.IsSmooth ∧
        M.integralPoints =
          B.depthMoyPrasad hT x (fun b => DepthIndex.ord (min (g b) (n : ℝ)))) ∧
      CellFactorizationAt B hT x (fun b => min (g b) (n : ℝ)) := by
  classical
  have hg0 : 0 ≤ g 0 := zero_le_of_isDepthConcave_ord hg
  have hnonneg : ∀ a ∈ relativeRoots B.i ∪ {0}, 0 ≤ g a := by
    rintro a (ha | ha)
    · exact hnn a ha
    · rw [Set.mem_singleton_iff.mp ha]
      exact hg0
  let trunc (n : ℕ) (a : characterLattice B.S) := min (g a) (n : ℝ)
  have htrunc (n : ℕ) :
      KPApartmentData.IsDepthConcave (i := B.i) (fun a => DepthIndex.ord (trunc n a)) :=
    isDepthConcave_truncate hg hnonneg (Nat.cast_nonneg n)
  have htrunc_nonneg (n : ℕ) (a : characterLattice B.S)
      (ha : a ∈ relativeRoots B.i ∪ {0}) : 0 ≤ trunc n a :=
    le_min (hnonneg a ha) (Nat.cast_nonneg n)
  have hshift (n : ℕ) (a : characterLattice B.S) :
      trunc (n + 1) a ≤ trunc n a + (1 : ℝ) := by
    change min (g a) (↑(n + 1 : ℕ) : ℝ) ≤ min (g a) (n : ℝ) + 1
    rw [Nat.cast_succ]
    by_cases hn : g a ≤ (n : ℝ)
    · rw [min_eq_left hn]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    · rw [min_eq_right (le_of_not_ge hn)]
      exact min_le_right _ _
  have hmono (n : ℕ) (a : characterLattice B.S) : trunc n a ≤ trunc (n + 1) a :=
    min_le_min le_rfl (Nat.cast_le.mpr (Nat.le_succ n))
  obtain ⟨E, hrep, N₀, hN₀s, hN₀pts, A, -⟩ := exists_minimalCongruentDepthZeroCell B hT x
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  have : ConnectedSpace G.X.left := B.isConnectedReductive.connectedSpace
  have hGgc : GeometricallyConnected G.X.hom := G.geometricallyConnected_of_connected
  induction n with
  | zero =>
    have hzero : ∀ a ∈ relativeRoots B.i ∪ {0}, trunc 0 a = 0 := by
      intro a ha
      simpa only [trunc, Nat.cast_zero] using min_eq_right (hnonneg a ha)
    exact ⟨⟨N₀, hN₀s, hN₀pts.trans (B.depthMoyPrasad_eq_zero hT x hzero).symm⟩,
      cellFactorizationAt_of_eq_zero B hT x hzero⟩
  | succ n ih =>
    obtain ⟨⟨M, hM, hMpts⟩, hcfn⟩ := ih
    have hnext0 : 0 ≤ trunc (n + 1) 0 := htrunc_nonneg _ _ (Or.inr rfl)
    have hnext2 (a : relativeRoots B.i)
        (ha : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i) :
        trunc (n + 1) (2 • (a : characterLattice B.S)) ≤ 2 * trunc (n + 1) a :=
      two_smul_le_of_isDepthConcave_ord (htrunc (n + 1)) a.2 ha
    choose N hNs hNc hNpts _ using fun o =>
      A.exists_concaveFactorModel hT hrep o (trunc (n + 1)) hnext0 hnext2
    have hle : B.depthMoyPrasad hT x (fun a => DepthIndex.ord (trunc (n + 1) a)) ≤
        M.integralPoints := by
      rw [hMpts]
      exact B.depthMoyPrasad_antitone hT x (htrunc_nonneg n 0 (Or.inr rfl))
        fun a _ => hmono n a
    have hker := congruenceSubgroupAt_le_depthMoyPrasad F B hT x (trunc n) (htrunc n)
      (fun a ha => htrunc_nonneg n a (Or.inl ha)) hcfn M hM hMpts 1
    have hcong : M.congruenceSubgroupAt 1 ≤
        B.depthMoyPrasad hT x (fun a => DepthIndex.ord (trunc (n + 1) a)) :=
      hker.trans (B.depthMoyPrasad_antitone hT x hnext0 (fun a _ => by simpa using hshift n a))
    have hgen := B.depthMoyPrasad_eq_iSup_of_factorSets hT x (trunc (n + 1)) hnext0
      (fun o => (N o).integralPoints.map (rationalPoints.map (A.genericMap o))) hNpts
    obtain ⟨M', hM', -, hM'pts⟩ := exists_smoothModel_of_generatingFactors hGgc M hM
      _ hle hcong A.genericGroup A.genericMap N hNs hNc hgen
    exact ⟨⟨M', hM', hM'pts⟩, hstep (trunc n) (trunc (n + 1)) (htrunc n) (htrunc (n + 1))
      (fun a ha => htrunc_nonneg n a ha) (fun a _ => hmono n a) (fun a _ => hshift n a)
      hcfn M hM hMpts⟩

/-- A truncation at an integer bounding `g` on the finite set `Φ ∪ {0}` agrees with `g` there. -/
private theorem exists_truncate_eq (B : MaximalUnramified.BuildingData F G)
    (g : characterLattice B.S → ℝ) :
    ∃ n : ℕ, ∀ a ∈ relativeRoots B.i ∪ {0}, min (g a) (n : ℝ) = g a := by
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  have hf : (relativeRoots B.i ∪ {0}).Finite := by
    have hs := B.isMaximalSplitTorus.1.1.finite_relativeRoots B.i
    exact hs.union (Set.finite_singleton 0)
  obtain ⟨r, hr⟩ := (hf.image g).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_ge r
  exact ⟨n, fun a ha => min_eq_left ((hr (Set.mem_image_of_mem g ha)).trans hn)⟩

/-- **Model existence at nonnegative real concave depths**, given the residue step. -/
theorem exists_smoothModel_of_nonnegative_concave
    (B : MaximalUnramified.BuildingData F G) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (hstep : CellFactorizationStep B hT x) (g : characterLattice B.S → ℝ)
    (hg : KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (g b)))
    (hnn : ∀ a ∈ relativeRoots B.i, 0 ≤ g a) :
    ∃ M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) G,
      M.IsSmooth ∧ M.integralPoints = B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)) := by
  obtain ⟨n, hn⟩ := exists_truncate_eq B g
  obtain ⟨M, hM, hMpts⟩ :=
    (exists_smoothModel_and_cellFactorizationAt_truncate B hT x hstep g hg hnn n).1
  exact ⟨M, hM, hMpts.trans (B.depthMoyPrasad_congr hT x fun a ha => by rw [hn a ha])⟩

/-- **The cell factorization at nonnegative real concave depths**, given the residue step. -/
theorem cellFactorizationAt_of_step
    (B : MaximalUnramified.BuildingData F G) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (hstep : CellFactorizationStep B hT x) (g : characterLattice B.S → ℝ)
    (hg : KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (g b)))
    (hnn : ∀ a ∈ relativeRoots B.i, 0 ≤ g a) : CellFactorizationAt B hT x g := by
  obtain ⟨n, hn⟩ := exists_truncate_eq B g
  exact cellFactorizationAt_congr B hT x hn
    (exists_smoothModel_and_cellFactorizationAt_truncate B hT x hstep g hg hnn n).2

end Langlands.BruhatTits.IntegralModels

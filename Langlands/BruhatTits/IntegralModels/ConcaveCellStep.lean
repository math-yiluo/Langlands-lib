import Langlands.BruhatTits.IntegralModels.ConcaveResidueExchange
import Langlands.BruhatTits.IntegralModels.MinimalCongruentModelExistence
import Langlands.GroupScheme.IntegralModel.OrderedCellResidueClosure
import Langlands.GroupScheme.IntegralModel.ReductionFactorLift

/-! # The residue step of the concave cell factorization

Let `d ≤ g ≤ d + 1` be concave and nonnegative on `Φ ∪ {0}`, let `M` be a smooth model of
`G(K)_{x,d}` and assume the cell factorization at `d`. Then the cell factorization holds at
`g`. The reduction of `G(K)_{x,g}` to the special fibre of `M` lies in the closure of the
ordered product of the residue images of the blocks at depth `g`, by the closed chamber
collection with the opposite-root exchanges of `ConcaveResidueExchange`. In the special fibre
of the open cell of `M`, the closure of a product of closed factor subgroups meets the cell
only in that product, so the residue coordinates of an element of `G(K)_{x,g}` lie in the
residue images of the factors at depth `g`. Smooth lifting and the first congruence subgroups
of the factors at depth `d` then put the coordinates themselves at depth `g`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal Pointwise
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false

namespace Langlands.BruhatTits.IntegralModels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

set_option maxHeartbeats 3200000 in
/-- **Coarse and fine models of an ordered cell.** In addition to the coarse factor models at
depth `d` with their open ordered cell in `M` (`exists_concaveCellModels`), there are smooth
factor models at depth `g` with geometrically connected fibres and homomorphisms to the coarse
factor models over the identity, whose integral points contain the first congruence subgroups
of the coarse factor models. -/
theorem exists_concaveCellRefinedModels (B : MaximalUnramified.BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (x : B.Apartment) (d g : characterLattice B.S → ℝ)
    (hdconc : KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (d b)))
    (hgconc : KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (g b)))
    (hdnn : ∀ a ∈ relativeRoots B.i ∪ {0}, 0 ≤ d a)
    (hdg : ∀ a ∈ relativeRoots B.i ∪ {0}, d a ≤ g a)
    (hgd : ∀ a ∈ relativeRoots B.i ∪ {0}, g a ≤ d a + 1)
    (hcf : CellFactorizationAt B hT x d)
    (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H) (hM : M.IsSmooth)
    (hpts : M.integralPoints = B.depthMoyPrasad hT x (fun b => DepthIndex.ord (d b)))
    (ν : cocharacterLattice B.S) (hν : IsGenericCocharacter B.i ν)
    {nneg npos : ℕ} (aneg : Fin nneg → relativeRoots B.i) (apos : Fin npos → relativeRoots B.i)
    (hanegi : Function.Injective aneg)
    (haneg : Set.range (fun j => (aneg j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i (-ν))
    (haposi : Function.Injective apos)
    (hapos : Set.range (fun j => (apos j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i ν) :
    ∃ (Gp : Fin (nneg + (npos + 1)) → GroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
      (incl : ∀ j, Gp j ⟶ H)
      (N : ∀ j, IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) (Gp j))
      (φ : ∀ j, (N j).Hom M (incl j))
      (Ng : ∀ j, IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) (Gp j))
      (_τ : ∀ j, (Ng j).Hom (N j) (𝟙 (Gp j))),
      (∀ j, (N j).IsSmooth) ∧ (∀ j, (Ng j).IsSmooth) ∧
      (∀ j, (Ng j).HasGeometricallyConnectedFibres) ∧
      IsOpenImmersion (RelativeRoot.orderedMultiplication fun j => (φ j).hom).left ∧
      (∀ j, (((N j).integralPoints.map (rationalPoints.map (incl j)) :
          Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
        B.concaveFactorSet hT x d (TorusRootModelFamilyData.orderedIntegralIndex (C := B)
          aneg apos j)) ∧
      (∀ j, (((Ng j).integralPoints.map (rationalPoints.map (incl j)) :
          Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
        B.concaveFactorSet hT x g (TorusRootModelFamilyData.orderedIntegralIndex (C := B)
          aneg apos j)) ∧
      (∀ j, (N j).congruenceSubgroupAt 1 ≤ (Ng j).integralPoints) := by
  have hd0 : 0 ≤ d 0 := hdnn 0 (Or.inr rfl)
  have hg0 : 0 ≤ g 0 := hd0.trans (hdg 0 (Or.inr rfl))
  have hd2 : ∀ a : relativeRoots B.i, 2 • (a : characterLattice B.S) ∈ relativeRoots B.i →
      d (2 • (a : characterLattice B.S)) ≤ 2 * d a := fun a h2a =>
    two_smul_le_of_isDepthConcave_ord hdconc a.2 h2a
  have hg2 : ∀ a : relativeRoots B.i, 2 • (a : characterLattice B.S) ∈ relativeRoots B.i →
      g (2 • (a : characterLattice B.S)) ≤ 2 * g a := fun a h2a =>
    two_smul_le_of_isDepthConcave_ord hgconc a.2 h2a
  obtain ⟨E, hrep, N₀, -, hN₀pts, A, hA⟩ := exists_minimalCongruentDepthZeroCell B hT x
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  have hcell := hA ν hν nneg npos aneg apos hanegi haneg haposi hapos
  let idx := TorusRootModelFamilyData.orderedIntegralIndex (C := B) aneg apos
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  have hid : ∀ {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
      (z : rationalPoints G), rationalPoints.map (𝟙 G) z = z := by
    intro G z
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  choose N hNs _ hNpts hNcong using fun j => A.exists_concaveFactorModel hT hrep (idx j) d hd0 hd2
  choose Ng hNgs hNgc hNgpts _ using fun j =>
    A.exists_concaveFactorModel hT hrep (idx j) g hg0 hg2
  have hφ : ∀ j, Nonempty ((N j).Hom M (A.genericMap (idx j))) := fun j =>
    hext _ _ (A.genericMap (idx j)) (N j) M (hNs j) fun z hz => by
      rw [hpts]
      apply B.concaveFactorSet_subset hT x d hd0 (idx j)
      rw [← hNpts j]
      exact ⟨z, hz, rfl⟩
  let φ := fun j => (hφ j).some
  have hτ : ∀ j, Nonempty ((Ng j).Hom (N j) (𝟙 _)) := fun j =>
    hext _ _ (𝟙 _) (Ng j) (N j) (hNgs j) fun z hz => by
      have h1 : rationalPoints.map (A.genericMap (idx j)) z ∈ B.concaveFactorSet hT x d (idx j) :=
        B.concaveFactorSet_antitone hT x hdg (idx j) (by rw [← hNgpts j]; exact ⟨z, hz, rfl⟩)
      rw [← hNpts j] at h1
      obtain ⟨z', hz', hzz'⟩ := h1
      rw [hid, ← A.genericMap_injective hrep (idx j) hzz']
      exact hz'
  have hker : ∀ j, (N j).congruenceSubgroupAt 1 ≤ (Ng j).integralPoints := by
    intro j z hz
    have h1 : rationalPoints.map (A.genericMap (idx j)) z ∈
        B.concaveFactorSet hT x (fun b => d b + (((1 : ℕ+) : ℕ) : ℝ)) (idx j) := by
      rw [← hNcong j 1]
      exact ⟨z, hz, rfl⟩
    have h2 : rationalPoints.map (A.genericMap (idx j)) z ∈ B.concaveFactorSet hT x g (idx j) :=
      B.concaveFactorSet_antitone hT x (fun b hb => by simpa using hgd b hb) (idx j) h1
    rw [← hNgpts j] at h2
    obtain ⟨z', hz', hzz'⟩ := h2
    rw [← A.genericMap_injective hrep (idx j) hzz']
    exact hz'
  exact ⟨fun j => A.genericGroup (idx j), fun j => A.genericMap (idx j), N, φ, Ng,
    fun j => (hτ j).some, hNs, hNgs, hNgc,
    A.isOpenImmersion_concaveCell hT hrep hN₀pts ν hν aneg apos hanegi haneg haposi hapos hcell
      d hdconc (fun a ha => hdnn a (Or.inl ha)) hcf M hM hpts N hNs hNpts φ, hNpts, hNgpts, hker⟩

set_option maxHeartbeats 12800000 in
/-- **The residue step of the cell factorization.** For concave `d ≤ g ≤ d + 1`, nonnegative on
`Φ ∪ {0}`, the cell factorization at `d` and a smooth model of `G(K)_{x,d}` give the cell
factorization at `g`. -/
theorem cellFactorizationStep (B : MaximalUnramified.BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (x : B.Apartment) : CellFactorizationStep B hT x := by
  classical
  intro d g hdconc hgconc hdnn hdg hgd hcf M hM hpts ν hν nneg npos aneg apos hanegi haneg haposi
    hapos u t v hu0 ht0 hv0 hprod
  obtain ⟨hdvr, hhens, hsep⟩ := fixedFieldIntegers_strictHenselian F
  let := hdvr
  let := hhens
  let := hsep
  have : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).isAlgClosed
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hRS : HasRelativeRootSystem B.i :=
    relativeRootSystem (UnramifiedClosure F) H B.isConnectedReductive B.S B.i
      B.isMaximalSplitTorus
  have hid : ∀ {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
      (z : rationalPoints G), rationalPoints.map (𝟙 G) z = z := by
    intro G z
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  let f : characterLattice B.S → DepthIndex := fun b => DepthIndex.ord (g b)
  have hd0 : 0 ≤ d 0 := hdnn 0 (Or.inr rfl)
  have hg0 : 0 ≤ g 0 := hd0.trans (hdg 0 (Or.inr rfl))
  have hPg : B.depthMoyPrasad hT x f ≤ M.integralPoints := by
    rw [hpts]
    exact B.depthMoyPrasad_antitone hT x hd0 hdg
  -- the factors lie at depth `d`
  have hprodd : (List.ofFn u).prod * t * (List.ofFn v).prod ∈
      B.depthMoyPrasad hT x (fun b => DepthIndex.ord (d b)) := by
    rw [← hpts]
    exact hPg hprod
  obtain ⟨hud, htd, hvd⟩ :=
    hcf ν hν nneg npos aneg apos hanegi haneg haposi hapos u t v hu0 ht0 hv0 hprodd
  -- coarse and fine models of the cell
  obtain ⟨Gp, incl, N, φ, Ng, τ, hNs, hNgs, hNgc, hopen, hNpts, hNgpts, hker⟩ :=
    exists_concaveCellRefinedModels B hT x d g hdconc hgconc hdnn hdg hgd hcf M hM hpts ν hν
      aneg apos hanegi haneg haposi hapos
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin (nneg + (npos + 1)) → Option (relativeRoots B.i),
      idx = TorusRootModelFamilyData.orderedIntegralIndex (C := B) aneg apos := ⟨_, rfl⟩
  rw [← hidx] at hNpts hNgpts
  have hidxNeg (j : Fin nneg) : idx (Fin.castAdd (npos + 1) j) = some (aneg j) := by
    rw [hidx]
    exact OrderedFixerFactorizationProof.orderedIntegralIndex_castAdd aneg apos j
  have hidxTorus : idx (Fin.natAdd nneg 0) = none := by
    rw [hidx]
    exact OrderedFixerFactorizationProof.orderedIntegralIndex_natAdd_zero aneg apos
  have hidxPos (k : Fin npos) : idx (Fin.natAdd nneg k.succ) = some (apos k) := by
    rw [hidx]
    exact OrderedFixerFactorizationProof.orderedIntegralIndex_natAdd_succ aneg apos k
  -- the coordinates as one family
  let p : Fin (nneg + (npos + 1)) → rationalPoints H := fun j =>
    Fin.addCases (motive := fun _ => rationalPoints H) u
      (Fin.cases (motive := fun _ => rationalPoints H) t v) j
  have hp (j : Fin (nneg + (npos + 1))) : p j ∈ B.concaveFactorSet hT x d (idx j) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [p, Fin.addCases_left]
      rw [hidxNeg]
      exact hud j
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp only [p, Fin.addCases_right, Fin.cases_zero]
        rw [hidxTorus]
        have h := htd
        rw [B.depthTorusFiltration_ord_of_nonneg hT hd0] at h
        exact h
      · simp only [p, Fin.addCases_right, Fin.cases_succ]
        rw [hidxPos]
        exact hvd k
  have hprodp : (List.ofFn p).prod = (List.ofFn u).prod * t * (List.ofFn v).prod := by
    rw [OrderedFixerFactorizationProof.list_prod_ofFn_eq]
    simp only [p, Fin.addCases_left, Fin.addCases_right, Fin.cases_zero, Fin.cases_succ]
  have hy : ∀ j, ∃ y : (N j).integralSections,
      rationalPoints.map (incl j) ((N j).integralPointMap y) = p j := by
    intro j
    have h := hp j
    rw [← hNpts j] at h
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := h
    exact ⟨y, hy⟩
  choose y hy using hy
  let m : M.integralSections := RelativeRoot.orderedPoints (fun j => (φ j).hom) y
  have hm : M.integralPointMap m = (List.ofFn u).prod * t * (List.ofFn v).prod := by
    rw [IntegralModel.integralPointMap_orderedPoints, ← hprodp]
    congr 1
    apply congrArg List.ofFn
    funext j
    exact hy j
  -- closed subgroups of the coarse special fibres with the residue images of the fine factors
  have hclosed : ∀ j, ∃ (Y : GroupScheme (Spec (CommRingCat.of
      (IsLocalRing.ResidueField (fixedFieldIntegers F))))) (ψ : Y ⟶ (N j).specialFibre),
      IsClosedSubgroup ψ ∧
        (rationalPoints.map ψ).range = (rationalPoints.map (τ j).specialFibreMap).range := by
    intro j
    have : Smooth (N j).group.X.hom := hNs j
    have : Smooth (N j).specialFibre.X.hom :=
      inferInstanceAs (Smooth (CategoryTheory.Limits.pullback.snd (N j).group.X.hom
        (IntegralModel.residueBaseMap (fixedFieldIntegers F))))
    have : IsAffineHom (N j).specialFibre.X.hom :=
      inferInstanceAs (IsAffineHom (CategoryTheory.Limits.pullback.snd (N j).group.X.hom
        (IntegralModel.residueBaseMap (fixedFieldIntegers F))))
    have hspec : ∀ _ : Unit, Smooth (Ng j).specialFibre.X.hom ∧
        IsAffineHom (Ng j).specialFibre.X.hom ∧ ConnectedSpace (Ng j).specialFibre.X.left := by
      intro _
      have : Smooth (Ng j).group.X.hom := hNgs j
      have : GeometricallyConnected (Ng j).group.X.hom := hNgc j
      exact ⟨inferInstanceAs (Smooth (CategoryTheory.Limits.pullback.snd (Ng j).group.X.hom
        (IntegralModel.residueBaseMap (fixedFieldIntegers F)))),
        inferInstanceAs (IsAffineHom (CategoryTheory.Limits.pullback.snd (Ng j).group.X.hom
        (IntegralModel.residueBaseMap (fixedFieldIntegers F)))),
        connectedSpace_specialFibre_of_geometricallyConnected (Ng j)⟩
    obtain ⟨Y, iY, -, -, hcl, hYpts⟩ :=
      exists_closedGeneratedSubgroup (fun _ : Unit => (τ j).specialFibreMap) hspec
    exact ⟨Y, iY, hcl, hYpts.trans iSup_const⟩
  choose Bj ψ hψcl hψpts using hclosed
  -- the closed collection in the special fibre of `M`
  let : TopologicalSpace (rationalPoints M.specialFibre) :=
    LeviGluing.rationalTopology M.specialFibre
  have : SeparatelyContinuousMul (rationalPoints M.specialFibre) :=
    LeviGluing.rationalSeparatelyContinuousMul M.specialFibre
  have hcl (S : Set (rationalPoints M.specialFibre)) :
      closure S = rationalPointClosure M.specialFibre S :=
    LeviGluing.closure_eq_rationalPointClosure M.specialFibre S
  let T : Subgroup (rationalPoints H) → Subgroup (rationalPoints M.specialFibre) :=
    RootGroupFamily.transport M.integralPointMap M.reduction
  let U : characterLattice B.S → Subgroup (rationalPoints M.specialFibre) := fun e =>
    T (B.depthRootBlock x f e)
  let Zκ := T (B.depthTorusImage hT (f 0))
  have hblockR {e : characterLattice B.S} (he : e ∈ relativeRoots B.i) :
      B.depthRootBlock x f e ≤ M.integralPointMap.range :=
    (depthRootBlock_le_depthMoyPrasad B hT x f he).trans hPg
  have hZR : B.depthTorusImage hT (f 0) ≤ M.integralPointMap.range :=
    (depthTorusImage_le_depthMoyPrasad B hT x f).trans hPg
  have hcomm : RootGroupFamily.Topological.HasCommutatorRelations B.i U :=
    RootGroupFamily.HasCommutatorRelations.transport M.integralPointMap_injective M.reduction
      (B.hasCommutatorRelations_depthRootBlock x f hS hRS hgconc) (fun e he => hblockR he)
  have hray : RootGroupFamily.HasRayProperty B.i :=
    KPApartmentData.hasRayProperty_of_rankOne hS
      (rootRankOneFactorization (UnramifiedClosure F) H B.isConnectedReductive B.S B.i
        B.isMaximalSplitTorus)
  have hneg : ∀ c ∈ relativeRoots B.i, -c ∈ relativeRoots B.i := fun c hc =>
    B.neg_mem_relativeRoots_of_hasOppositeFactorPairs B.hasOppositeFactorPairs ⟨c, hc⟩
  have hdouble : ∀ c ∈ relativeRoots B.i, 2 • c ∈ relativeRoots B.i → U (2 • c) ≤ U c :=
    fun c hc h2c => RootGroupFamily.transport_mono (by
      rw [← depthDoubleFiltration_eq_depthRootBlock B x f hc h2c]
      exact le_sup_right)
  have hZ : ∀ c, Zκ ≤ Subgroup.normalizer (U c : Set (rationalPoints M.specialFibre)) :=
    fun c => RootGroupFamily.transport_le_normalizer
      (B.depthTorusImage_le_normalizer_depthRootBlock hT _ x f c)
  have hex : ∀ c ∈ relativeRoots B.i, (U (-c) : Set (rationalPoints M.specialFibre)) * U c ⊆
      closure ((U c : Set (rationalPoints M.specialFibre)) * U (-c) * Zκ) := fun c hc => by
    rw [hcl]
    exact transport_mul_subset_rationalPointClosure B hT x d g hdconc hgconc hdnn hdg hcf M hM
      hpts hc
  have hcoll := RootGroupFamily.iSup_sup_subset_closure_negative_middle_positive hcomm
    (hS.finite_relativeRoots B.i) hray hneg hdouble hZ hex ν hν
  -- the reduction of `m` lies in the generated subgroup
  have hmK : M.reduction m ∈ (⨆ α : relativeRoots B.i, U α) ⊔ Zκ := by
    have hle : B.depthMoyPrasad hT x f ≤ RootGroupFamily.pullback M.integralPointMap
        M.reduction ((⨆ α : relativeRoots B.i, U α) ⊔ Zκ) := by
      refine sup_le ?_ (iSup_le fun a => ?_)
      · exact (RootGroupFamily.le_pullback_transport hZR).trans
          (RootGroupFamily.pullback_mono le_sup_right)
      · exact ((le_sup_left : _ ≤ B.depthRootBlock x f a).trans
          (RootGroupFamily.le_pullback_transport (hblockR a.2))).trans
          (RootGroupFamily.pullback_mono
            (le_sup_of_le_left (le_iSup (fun α : relativeRoots B.i => U α) a)))
    have hγ : M.integralPointMap m ∈ B.depthMoyPrasad hT x f := by
      rw [hm]
      exact hprod
    obtain ⟨m', hm', hmm'⟩ := hle hγ
    rw [← M.integralPointMap_injective hmm']
    exact hm'
  -- elements of the fine factor sets give residue points in the closed subgroups
  have hposEl (j : Fin (nneg + (npos + 1))) {b : rationalPoints H}
      (hb : b ∈ B.concaveFactorSet hT x g (idx j)) :
      ∃ s : M.integralSections, M.integralPointMap s = b ∧ ∃ z : rationalPoints (Bj j),
        rationalPoints.map (φ j).specialFibreMap (rationalPoints.map (ψ j) z) =
          M.reduction s := by
    rw [← hNgpts j] at hb
    obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hb
    have hz : rationalPoints.map (τ j).specialFibreMap ((Ng j).reduction w) ∈
        (rationalPoints.map (ψ j)).range := by
      rw [hψpts j]
      exact ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := hz
    refine ⟨rationalPoints.map (φ j).hom (rationalPoints.map (τ j).hom w), ?_, z, ?_⟩
    · rw [(φ j).integralPointMap_naturality, (τ j).integralPointMap_naturality, hid]
    · rw [hz, (φ j).reduction_naturality, (τ j).reduction_naturality]
  have hUspan (μs : cocharacterLattice B.S) :
      (⨆ b : positiveRelativeRoots B.i μs, U b) ≤
        T (B.concaveRootSpan x f (positiveRelativeRoots B.i μs)) :=
    iSup_le fun b => RootGroupFamily.transport_mono (by
      rw [← B.iSup_depthRootBlock_positiveRelativeRoots x f μs]
      exact le_iSup (fun b : positiveRelativeRoots B.i μs => B.depthRootBlock x f b) b)
  have hspanEl (μs : cocharacterLattice B.S) {n : ℕ} (a : Fin n → relativeRoots B.i)
      (ha : Set.range (fun j => (a j : characterLattice B.S)) =
        RelativeRoot.indivisiblePositiveRoots B.i μs)
      (pos : Fin n → Fin (nneg + (npos + 1))) (hpos : ∀ j, idx (pos j) = some (a j))
      {ξ : rationalPoints M.specialFibre}
      (hξ : ξ ∈ T (B.concaveRootSpan x f (positiveRelativeRoots B.i μs))) :
      ∃ xs : Fin n → rationalPoints M.specialFibre,
        (∀ j, ∃ z : rationalPoints (Bj (pos j)),
          rationalPoints.map (φ (pos j)).specialFibreMap (rationalPoints.map (ψ (pos j)) z) =
            xs j) ∧ (List.ofFn xs).prod = ξ := by
    obtain ⟨s, hs, rfl⟩ := hξ
    have hs' : M.integralPointMap s ∈ Set.range
        (B.apartment.orderedFiltrationBlockProduct x g (fun j => (a j : characterLattice B.S))) := by
      rw [B.range_orderedFiltrationBlockProduct_eq_concaveRootSpan x g hgconc μs _ ha]
      exact hs
    obtain ⟨bs, hbs⟩ := hs'
    have hb (j : Fin n) : (bs j : rationalPoints H) ∈ B.concaveFactorSet hT x g (idx (pos j)) := by
      rw [hpos j]
      exact (bs j).property
    choose sj hsj zj hzj using fun j => hposEl (pos j) (hb j)
    refine ⟨fun j => M.reduction (sj j), fun j => ⟨zj j, hzj j⟩, ?_⟩
    have hs0 : M.integralPointMap (List.ofFn sj).prod = M.integralPointMap s := by
      rw [map_list_prod, List.map_ofFn, ← hbs]
      unfold KPApartmentData.orderedFiltrationBlockProduct
      congr 1
      apply congrArg List.ofFn
      funext j
      exact hsj j
    rw [← M.integralPointMap_injective hs0, map_list_prod, List.map_ofFn]
    rfl
  have htorEl {ξ : rationalPoints M.specialFibre} (hξ : ξ ∈ Zκ) :
      ∃ z : rationalPoints (Bj (Fin.natAdd nneg 0)),
        rationalPoints.map (φ (Fin.natAdd nneg 0)).specialFibreMap
          (rationalPoints.map (ψ (Fin.natAdd nneg 0)) z) = ξ := by
    obtain ⟨s, hs, rfl⟩ := hξ
    have hb : M.integralPointMap s ∈ B.concaveFactorSet hT x g (idx (Fin.natAdd nneg 0)) := by
      rw [hidxTorus]
      have h : M.integralPointMap s ∈ (B.depthTorusFiltration hT (DepthIndex.ord (g 0))).map
          (rationalPoints.map B.centralizer.j) := hs
      rw [B.depthTorusFiltration_ord_of_nonneg hT hg0] at h
      exact h
    obtain ⟨s', hs', z, hz⟩ := hposEl _ hb
    rw [← M.integralPointMap_injective hs']
    exact ⟨z, hz⟩
  have hRange : ((⨆ b : positiveRelativeRoots B.i (-ν), U b : Subgroup _) :
        Set (rationalPoints M.specialFibre)) * Zκ *
        ((⨆ b : positiveRelativeRoots B.i ν, U b : Subgroup _) :
          Set (rationalPoints M.specialFibre)) ⊆
      Set.range (fun z : ∀ j, rationalPoints (Bj j) =>
        RelativeRoot.orderedPoints (fun j => (φ j).specialFibreMap)
          (fun j => rationalPoints.map (ψ j) (z j))) := by
    rintro _ ⟨_, ⟨a, ha, zt, hzt, rfl⟩, b, hb, rfl⟩
    obtain ⟨xs, hxs, hxsprod⟩ := hspanEl (-ν) aneg haneg (fun j => Fin.castAdd (npos + 1) j)
      hidxNeg (hUspan (-ν) ha)
    obtain ⟨ys, hys, hysprod⟩ := hspanEl ν apos hapos (fun k => Fin.natAdd nneg k.succ)
      hidxPos (hUspan ν hb)
    obtain ⟨z₀, hz₀⟩ := htorEl hzt
    let e : Fin (nneg + (npos + 1)) → rationalPoints M.specialFibre := fun j =>
      Fin.addCases (motive := fun _ => rationalPoints M.specialFibre) xs
        (Fin.cases (motive := fun _ => rationalPoints M.specialFibre) zt ys) j
    have he : ∀ j, ∃ w : rationalPoints (Bj j),
        rationalPoints.map (φ j).specialFibreMap (rationalPoints.map (ψ j) w) = e j := by
      intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [e, Fin.addCases_left]
        exact hxs j
      · refine Fin.cases ?_ (fun k => ?_) j
        · simp only [e, Fin.addCases_right, Fin.cases_zero]
          exact ⟨z₀, hz₀⟩
        · simp only [e, Fin.addCases_right, Fin.cases_succ]
          exact hys k
    choose w hw using he
    refine ⟨w, ?_⟩
    have hop : RelativeRoot.orderedPoints (fun j => (φ j).specialFibreMap)
        (fun j => rationalPoints.map (ψ j) (w j)) = (List.ofFn e).prod := by
      unfold RelativeRoot.orderedPoints
      congr 1
      apply congrArg List.ofFn
      funext j
      rw [← hw j]
      rfl
    change RelativeRoot.orderedPoints (fun j => (φ j).specialFibreMap)
        (fun j => rationalPoints.map (ψ j) (w j)) = a * zt * b
    rw [hop, OrderedFixerFactorizationProof.list_prod_ofFn_eq]
    simp only [e, Fin.addCases_left, Fin.addCases_right, Fin.cases_zero, Fin.cases_succ]
    rw [hxsprod, hysprod]
  -- the residue coordinates lie in the residue images of the fine factors
  have hopenκ := IntegralModel.isOpenImmersion_orderedMultiplication_specialFibre φ hopen
  have hyκ : RelativeRoot.orderedPoints (fun j => (φ j).specialFibreMap)
      (fun j => (N j).reduction (y j)) ∈ rationalPointClosure M.specialFibre
        (Set.range (fun z : ∀ j, rationalPoints (Bj j) =>
          RelativeRoot.orderedPoints (fun j => (φ j).specialFibreMap)
            (fun j => rationalPoints.map (ψ j) (z j)))) := by
    rw [← IntegralModel.reduction_orderedPoints φ y]
    have h1 := hcoll hmK
    rw [hcl] at h1
    exact rationalPointClosure_mono hRange h1
  have hmemτ (j : Fin (nneg + (npos + 1))) :
      (N j).reduction (y j) ∈ (rationalPoints.map (τ j).specialFibreMap).range := by
    rw [← hψpts j]
    exact IntegralModel.mem_ranges_of_orderedPoints_mem_closure
      (fun j => (φ j).specialFibreMap) ψ hψcl hopenκ _ hyκ j
  -- lifting to the fine factor models
  have hpg (j : Fin (nneg + (npos + 1))) : p j ∈ B.concaveFactorSet hT x g (idx j) := by
    obtain ⟨w, hw⟩ := IntegralModel.exists_integralSection_lift_of_mem_reductionRange (τ j)
      (hNgs j) (hker j) (y j) (hmemτ j)
    rw [← hNgpts j, ← hy j, ← hw]
    refine ⟨_, ⟨w, rfl⟩, ?_⟩
    have h := (τ j).integralPointMap_naturality w
    change (N j).integralPointMap (w ≫ (τ j).hom.hom.hom) = _ at h
    rw [h, hid]
  refine ⟨fun j => ?_, ?_, fun k => ?_⟩
  · have h := hpg (Fin.castAdd (npos + 1) j)
    rw [hidxNeg] at h
    simp only [p, Fin.addCases_left] at h
    exact h
  · have h := hpg (Fin.natAdd nneg 0)
    rw [hidxTorus] at h
    simp only [p, Fin.addCases_right, Fin.cases_zero] at h
    rw [B.depthTorusFiltration_ord_of_nonneg hT hg0]
    exact h
  · have h := hpg (Fin.natAdd nneg k.succ)
    rw [hidxPos] at h
    simp only [p, Fin.addCases_right, Fin.cases_succ] at h
    exact h

end Langlands.BruhatTits.IntegralModels

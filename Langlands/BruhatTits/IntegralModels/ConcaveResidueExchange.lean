import Langlands.BruhatTits.IntegralModels.ConcaveOrdinaryModelExistence
import Langlands.BruhatTits.IntegralModels.MinimalCongruentPowerTorsion
import Langlands.Geometry.Building.KPConcaveZeroRayCell
import Langlands.Geometry.Building.RootGroupFamilyResidueCollection
import Langlands.GroupScheme.Absolute.RationalProductSlicing
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelOpenContainment
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelOrderedCell
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Reductive.SplitLeviGluingRationalDensity
import Langlands.Geometry.Building.ClosureBlockExchange

/-! # Opposite-root exchange in the special fibre of a model at concave depth

Let `d ≤ g` be concave depth functions, nonnegative on `Φ ∪ {0}`, let `M` be a smooth model of
`G(K)_{x,d}` and assume the cell factorization at `d`. The blocks of `G(K)_{x,g}` and its torus
term are transported to the special fibre of `M` by reduction of integral sections. This file
proves that the transported blocks of opposite roots exchange up to the closure of rational
points. If the ray sum `g(c) + g(-c)` vanishes, products located in the special fibre of the
open cell of `M` for a cocharacter negative on `c` exchange by the rank-one calculation in the
generic cell, and slicing extends this to all products.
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
/-- **Models of an ordered cell at a concave depth.** Given the cell factorization at `d` and a
smooth model `M` of `G(K)_{x,d}`, for every generic cocharacter and injective enumerations of
the indivisible roots of both signs there are smooth factor models over the factor groups,
whose integral points map onto the factor sets at depth `d`, with model homomorphisms into `M`
whose ordered multiplication is an open immersion. -/
theorem exists_concaveCellModels (B : MaximalUnramified.BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (x : B.Apartment) (d : characterLattice B.S → ℝ)
    (hconc : KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (d b)))
    (hnn : ∀ a ∈ relativeRoots B.i, 0 ≤ d a) (hcf : CellFactorizationAt B hT x d)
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
      (φ : ∀ j, (N j).Hom M (incl j)),
      (∀ j, (N j).IsSmooth) ∧
      IsOpenImmersion (RelativeRoot.orderedMultiplication fun j => (φ j).hom).left ∧
      ∀ j, (((N j).integralPoints.map (rationalPoints.map (incl j)) :
          Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
        B.concaveFactorSet hT x d (TorusRootModelFamilyData.orderedIntegralIndex (C := B)
          aneg apos j) := by
  have h0 : 0 ≤ d 0 := zero_le_of_isDepthConcave_ord hconc
  have h2 : ∀ a : relativeRoots B.i, 2 • (a : characterLattice B.S) ∈ relativeRoots B.i →
      d (2 • (a : characterLattice B.S)) ≤ 2 * d a := fun a h2a =>
    two_smul_le_of_isDepthConcave_ord hconc a.2 h2a
  obtain ⟨E, hrep, N₀, -, hN₀pts, A, hA⟩ := exists_minimalCongruentDepthZeroCell B hT x
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  have hcell := hA ν hν nneg npos aneg apos hanegi haneg haposi hapos
  let idx := TorusRootModelFamilyData.orderedIntegralIndex (C := B) aneg apos
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  choose N hNs _ hNpts _ using fun j => A.exists_concaveFactorModel hT hrep (idx j) d h0 h2
  have hφ : ∀ j, Nonempty ((N j).Hom M (A.genericMap (idx j))) := fun j =>
    hext _ _ (A.genericMap (idx j)) (N j) M (hNs j) fun z hz => by
      rw [hpts]
      apply B.concaveFactorSet_subset hT x d h0 (idx j)
      rw [← hNpts j]
      exact ⟨z, hz, rfl⟩
  let φ := fun j => (hφ j).some
  exact ⟨fun j => A.genericGroup (idx j), fun j => A.genericMap (idx j), N, φ, hNs,
    A.isOpenImmersion_concaveCell hT hrep hN₀pts ν hν aneg apos hanegi haneg haposi hapos hcell
      d hconc hnn hcf M hM hpts N hNs hNpts φ, hNpts⟩

omit [IsAffineHom H.X.hom] in
/-- An integral section whose closed point lies in the range of an open ordered cell is an
ordered product of integral sections of the factor models. -/
theorem exists_orderedPoints_eq_of_mem_range {n : ℕ}
    {Gp : Fin n → GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    {incl : ∀ j, Gp j ⟶ H}
    {N : ∀ j, IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) (Gp j)}
    {M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H}
    (φ : ∀ j, (N j).Hom M (incl j))
    (hopen : IsOpenImmersion (RelativeRoot.orderedMultiplication fun j => (φ j).hom).left)
    (m : M.integralSections)
    (hm : m.left (IsLocalRing.closedPoint (fixedFieldIntegers F)) ∈
      Set.range (RelativeRoot.orderedMultiplication fun j => (φ j).hom).left) :
    ∃ y : ∀ j, (N j).integralSections,
      RelativeRoot.orderedPoints (fun j => (φ j).hom) y = m := by
  obtain ⟨z, hz⟩ := IntegralModel.exists_section_lift_of_closedPoint_mem
    (RelativeRoot.orderedMultiplication fun j => (φ j).hom) m hm
  exact ⟨RelativeRoot.finiteProductPointsEquiv _ _ z,
    (RelativeRoot.comp_orderedMultiplication _ z).symm.trans hz⟩

/-- A ray block at a root lies in `G(K)_{x,f}`. -/
theorem depthRootBlock_le_depthMoyPrasad (B : MaximalUnramified.BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (x : B.Apartment) (f : characterLattice B.S → DepthIndex)
    {e : characterLattice B.S} (he : e ∈ relativeRoots B.i) :
    B.depthRootBlock x f e ≤ B.depthMoyPrasad hT x f := by
  classical
  have hroot (a : relativeRoots B.i) :
      B.apartment.depthFiltration x a (f a) ≤ B.depthMoyPrasad hT x f :=
    le_sup_of_le_right (le_iSup (fun a : relativeRoots B.i =>
      B.apartment.depthFiltration x a (f a)) a)
  refine sup_le (hroot ⟨e, he⟩) ?_
  unfold MaximalUnramified.BuildingData.depthDoubleFiltration
  split_ifs with h2
  · exact hroot ⟨2 • e, h2⟩
  · exact bot_le

/-- The torus term at `f(0)` lies in `G(K)_{x,f}`. -/
theorem depthTorusImage_le_depthMoyPrasad (B : MaximalUnramified.BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (x : B.Apartment) (f : characterLattice B.S → DepthIndex) :
    B.depthTorusImage hT (f 0) ≤ B.depthMoyPrasad hT x f :=
  le_sup_left

set_option maxHeartbeats 6400000 in
/-- **Opposite rays of depth zero in the special fibre.** Let `d ≤ g` be concave and
nonnegative on `Φ ∪ {0}`, assume the cell factorization at `d`, and let `M` be a smooth model
of `G(K)_{x,d}`. For a root `c` with `g(c) + g(-c) = 0`, the transports to the special fibre of
the blocks of `-c` and `c` at depth `g` satisfy
`T(U_{-c}) T(U_c) ⊆ closure (T(U_c) T(U_{-c}) T(Z_{g(0)}))`. -/
theorem transport_mul_subset_rationalPointClosure_of_zero_ray
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)
    (d g : characterLattice B.S → ℝ)
    (hdconc : KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (d b)))
    (hgconc : KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (g b)))
    (hdnn : ∀ a ∈ relativeRoots B.i ∪ {0}, 0 ≤ d a)
    (hdg : ∀ a ∈ relativeRoots B.i ∪ {0}, d a ≤ g a)
    (hcf : CellFactorizationAt B hT x d)
    (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H) (hM : M.IsSmooth)
    (hpts : M.integralPoints = B.depthMoyPrasad hT x (fun b => DepthIndex.ord (d b)))
    {c : characterLattice B.S} (hc : c ∈ relativeRoots B.i) (hsum : g c + g (-c) = 0) :
    (RootGroupFamily.transport M.integralPointMap M.reduction
        (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) (-c)) :
          Set (rationalPoints M.specialFibre)) *
      RootGroupFamily.transport M.integralPointMap M.reduction
        (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) c) ⊆
    rationalPointClosure M.specialFibre
      ((RootGroupFamily.transport M.integralPointMap M.reduction
          (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) c) :
            Set (rationalPoints M.specialFibre)) *
        RootGroupFamily.transport M.integralPointMap M.reduction
          (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) (-c)) *
        RootGroupFamily.transport M.integralPointMap M.reduction
          (B.depthTorusImage hT (DepthIndex.ord (g 0)))) := by
  classical
  obtain ⟨hdvr, hhens, hsep⟩ := fixedFieldIntegers_strictHenselian F
  let := hdvr
  let := hhens
  let := hsep
  have : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).isAlgClosed
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  have hnc : -c ∈ relativeRoots B.i :=
    B.neg_mem_relativeRoots_of_hasOppositeFactorPairs B.hasOppositeFactorPairs ⟨c, hc⟩
  -- the values of `g` and `d` on the ray and at zero
  have hgnn : ∀ a ∈ relativeRoots B.i ∪ {0}, 0 ≤ g a := fun a ha =>
    (hdnn a ha).trans (hdg a ha)
  have hgc : g c = 0 := by linarith [hgnn c (Or.inl hc), hgnn (-c) (Or.inl hnc)]
  have hgnc : g (-c) = 0 := by linarith [hgnn c (Or.inl hc), hgnn (-c) (Or.inl hnc)]
  have hg0 : g 0 = 0 := by
    have h : DepthIndex.ord (g 0) ≤ DepthIndex.ord (g c) + DepthIndex.ord (g (-c)) := by
      simpa only [add_neg_cancel] using
        hgconc c (Or.inl hc) (-c) (Or.inl hnc) (Or.inr (by simp))
    rw [DepthIndex.ord_add_ord, DepthIndex.ord_le_ord] at h
    linarith [hgnn 0 (Or.inr rfl)]
  have hd0 : d 0 = 0 := le_antisymm (hg0 ▸ hdg 0 (Or.inr rfl)) (hdnn 0 (Or.inr rfl))
  have hg2 (e : characterLattice B.S) (he : e ∈ relativeRoots B.i) (hge : g e = 0)
      (h2e : 2 • e ∈ relativeRoots B.i) : g (2 • e) = 0 :=
    le_antisymm (by linarith [two_smul_le_of_isDepthConcave_ord hgconc he h2e])
      (hgnn _ (Or.inl h2e))
  have hPg : B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)) ≤ M.integralPoints := by
    rw [hpts]
    exact B.depthMoyPrasad_antitone hT x (hdnn 0 (Or.inr rfl)) hdg
  -- fine models on the two rays
  obtain ⟨E, hrep, N₀, -, -, A, -⟩ := exists_minimalCongruentDepthZeroCell B hT x
  have hg0' : 0 ≤ g 0 := hgnn 0 (Or.inr rfl)
  have hg2' : ∀ a : relativeRoots B.i, 2 • (a : characterLattice B.S) ∈ relativeRoots B.i →
      g (2 • (a : characterLattice B.S)) ≤ 2 * g a := fun a h2a =>
    two_smul_le_of_isDepthConcave_ord hgconc a.2 h2a
  let on : Option (relativeRoots B.i) := some ⟨-c, hnc⟩
  let op : Option (relativeRoots B.i) := some ⟨c, hc⟩
  obtain ⟨Nn, hNns, hNnc, hNnpts, -⟩ := A.exists_concaveFactorModel hT hrep on g hg0' hg2'
  obtain ⟨Np, hNps, hNpc, hNppts, -⟩ := A.exists_concaveFactorModel hT hrep op g hg0' hg2'
  have hψn : Nonempty (Nn.Hom M (A.genericMap on)) :=
    hext _ _ (A.genericMap on) Nn M hNns fun z hz => by
      apply hPg
      apply B.concaveFactorSet_subset hT x g hg0' on
      rw [← hNnpts]
      exact ⟨z, hz, rfl⟩
  have hψp : Nonempty (Np.Hom M (A.genericMap op)) :=
    hext _ _ (A.genericMap op) Np M hNps fun z hz => by
      apply hPg
      apply B.concaveFactorSet_subset hT x g hg0' op
      rw [← hNppts]
      exact ⟨z, hz, rfl⟩
  let ψn := hψn.some
  let ψp := hψp.some
  have hblockn : (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) (-c) :
      Set (rationalPoints H)) = ((Nn.integralPoints.map (rationalPoints.map (A.genericMap on)) :
        Subgroup (rationalPoints H)) : Set (rationalPoints H)) := by
    rw [B.coe_depthRootBlock_ord x g hnc, hNnpts]
    rfl
  have hblockp : (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) c :
      Set (rationalPoints H)) = ((Np.integralPoints.map (rationalPoints.map (A.genericMap op)) :
        Subgroup (rationalPoints H)) : Set (rationalPoints H)) := by
    rw [B.coe_depthRootBlock_ord x g hc, hNppts]
    rfl
  -- the special fibres of the fine models are irreducible
  have : Smooth Nn.group.X.hom := hNns
  have : GeometricallyConnected Nn.group.X.hom := hNnc
  have : Smooth Nn.specialFibre.X.hom :=
    inferInstanceAs (Smooth (CategoryTheory.Limits.pullback.snd Nn.group.X.hom
      (IntegralModel.residueBaseMap (fixedFieldIntegers F))))
  have : ConnectedSpace Nn.specialFibre.X.left :=
    connectedSpace_specialFibre_of_geometricallyConnected Nn
  have : IrreducibleSpace Nn.specialFibre.X.left :=
    DynamicConnected.irreducibleSpace_of_smooth _
  have : Smooth Np.group.X.hom := hNps
  have : GeometricallyConnected Np.group.X.hom := hNpc
  have : Smooth Np.specialFibre.X.hom :=
    inferInstanceAs (Smooth (CategoryTheory.Limits.pullback.snd Np.group.X.hom
      (IntegralModel.residueBaseMap (fixedFieldIntegers F))))
  have : ConnectedSpace Np.specialFibre.X.left :=
    connectedSpace_specialFibre_of_geometricallyConnected Np
  have : IrreducibleSpace Np.specialFibre.X.left :=
    DynamicConnected.irreducibleSpace_of_smooth _
  -- a cocharacter negative on `c` and the open cell of `M` for it
  obtain ⟨ν₀, hν₀⟩ := B.isMaximalSplitTorus.1.1.exists_genericCocharacter B.i
  obtain ⟨ν', hν', hcν'⟩ : ∃ ν' : cocharacterLattice B.S,
      IsGenericCocharacter B.i ν' ∧ latticePairing B.S c ν' < 0 := by
    rcases lt_or_gt_of_ne (hν₀ c hc) with h | h
    · exact ⟨ν₀, hν₀, h⟩
    · refine ⟨-ν₀, fun a ha => ?_, ?_⟩
      · rw [map_neg]
        exact neg_ne_zero.mpr (hν₀ a ha)
      · rw [map_neg]
        exact neg_neg_of_pos h
  obtain ⟨nneg, aneg, hanegi, haneg⟩ :=
    B.exists_indivisiblePositiveRoots_injective_enumeration (-ν')
  obtain ⟨npos, apos, haposi, hapos⟩ :=
    B.exists_indivisiblePositiveRoots_injective_enumeration ν'
  obtain ⟨Gp, incl, N, φ, -, hopen, hNpts⟩ := exists_concaveCellModels B hT x d hdconc
    (fun a ha => hdnn a (Or.inl ha)) hcf M hM hpts ν' hν' aneg apos hanegi haneg haposi hapos
  let cell := RelativeRoot.orderedMultiplication fun j => (φ j).hom
  have : IsOpenImmersion cell.left := hopen
  let Ω : M.specialFibre.X.left.Opens := M.specialFibreProjection ⁻¹ᵁ cell.left.opensRange
  have hΩ : (1 : rationalPoints M.specialFibre).left
      (IsLocalRing.closedPoint (IsLocalRing.ResidueField (fixedFieldIntegers F))) ∈ Ω := by
    change M.specialFibreProjection _ ∈ Set.range cell.left
    rw [← map_one M.reduction, IntegralModel.specialFibreProjection_reduction,
      IntegralModel.one_eq_comp_orderedMultiplication (fun j => (φ j).hom)]
    refine ⟨((RelativeRoot.finiteProductPointsEquiv (fun j => (N j).group)
      (Over.mk (𝟙 (Spec (CommRingCat.of (fixedFieldIntegers F)))))).symm 1).left
        (IsLocalRing.closedPoint (fixedFieldIntegers F)), ?_⟩
    rw [← Scheme.Hom.comp_apply]
    rfl
  let Tc := RootGroupFamily.transport M.integralPointMap M.reduction
    (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) c)
  let Tnc := RootGroupFamily.transport M.integralPointMap M.reduction
    (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) (-c))
  let TZ := RootGroupFamily.transport M.integralPointMap M.reduction
    (B.depthTorusImage hT (DepthIndex.ord (g 0)))
  have hTZ : TZ ≤ Subgroup.normalizer (Tnc : Set (rationalPoints M.specialFibre)) :=
    RootGroupFamily.transport_le_normalizer
      (B.depthTorusImage_le_normalizer_depthRootBlock hT _ x _ (-c))
  have hreorder : (Tc : Set (rationalPoints M.specialFibre)) * TZ * Tnc =
      (Tc : Set (rationalPoints M.specialFibre)) * Tnc * TZ := by
    rw [mul_assoc, Subgroup.set_mul_normalizer_comm (TZ : Set (rationalPoints M.specialFibre))
      Tnc hTZ, ← mul_assoc]
  have hrange (S : Subgroup (rationalPoints H))
      (hS : S ≤ B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b))) :
      S ≤ M.integralPointMap.range :=
    hS.trans hPg
  have hS : ∀ (p : rationalPoints Nn.specialFibre) (q : rationalPoints Np.specialFibre),
      (rationalPoints.map ψn.specialFibreMap p * rationalPoints.map ψp.specialFibreMap q).left
          (IsLocalRing.closedPoint (IsLocalRing.ResidueField (fixedFieldIntegers F))) ∈ Ω →
        rationalPoints.map ψn.specialFibreMap p * rationalPoints.map ψp.specialFibreMap q ∈
          (Tc : Set (rationalPoints M.specialFibre)) * Tnc * TZ := by
    intro p q hpq
    obtain ⟨w, rfl⟩ := Nn.reduction_surjective hNns p
    obtain ⟨w', rfl⟩ := Np.reduction_surjective hNps q
    let m : M.integralSections := rationalPoints.map ψn.hom w * rationalPoints.map ψp.hom w'
    have hred : M.reduction m = rationalPoints.map ψn.specialFibreMap (Nn.reduction w) *
        rationalPoints.map ψp.specialFibreMap (Np.reduction w') := by
      rw [map_mul, ψn.reduction_naturality, ψp.reduction_naturality]
    rw [← hred] at hpq ⊢
    have hloc : m.left (IsLocalRing.closedPoint (fixedFieldIntegers F)) ∈ Set.range cell.left := by
      have h : M.specialFibreProjection ((M.reduction m).left
          (IsLocalRing.closedPoint (IsLocalRing.ResidueField (fixedFieldIntegers F)))) ∈
            Set.range cell.left := hpq
      rwa [IntegralModel.specialFibreProjection_reduction] at h
    obtain ⟨y, hy⟩ := exists_orderedPoints_eq_of_mem_range φ hopen m hloc
    let pf (j : Fin (nneg + (npos + 1))) := rationalPoints.map (incl j) ((N j).integralPointMap (y j))
    have hpf (j : Fin (nneg + (npos + 1))) : pf j ∈ B.concaveFactorSet hT x d
        (TorusRootModelFamilyData.orderedIntegralIndex (C := B) aneg apos j) := by
      rw [← hNpts j]
      exact ⟨_, ⟨y j, rfl⟩, rfl⟩
    have hγ : M.integralPointMap m = (List.ofFn pf).prod := by
      rw [← hy, IntegralModel.integralPointMap_orderedPoints]
    rw [OrderedFixerFactorizationProof.list_prod_ofFn_eq] at hγ
    have hmG : M.integralPointMap m =
        rationalPoints.map (A.genericMap on) (Nn.integralPointMap w) *
          rationalPoints.map (A.genericMap op) (Np.integralPointMap w') := by
      rw [map_mul, ψn.integralPointMap_naturality, ψp.integralPointMap_naturality]
    have hpG : rationalPoints.map (A.genericMap on) (Nn.integralPointMap w) ∈
        B.depthRootBlock x (fun b => DepthIndex.ord (g b)) (-c) := by
      change _ ∈ (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) (-c) :
        Set (rationalPoints H))
      rw [hblockn]
      exact ⟨_, ⟨w, rfl⟩, rfl⟩
    have hqG : rationalPoints.map (A.genericMap op) (Np.integralPointMap w') ∈
        B.depthRootBlock x (fun b => DepthIndex.ord (g b)) c := by
      change _ ∈ (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) c :
        Set (rationalPoints H))
      rw [hblockp]
      exact ⟨_, ⟨w', rfl⟩, rfl⟩
    have hu (j : Fin nneg) : pf (Fin.castAdd (npos + 1) j) ∈
        B.apartment.filtrationBlock x d (aneg j) := by
      have h := hpf (Fin.castAdd (npos + 1) j)
      rw [OrderedFixerFactorizationProof.orderedIntegralIndex_castAdd] at h
      exact h
    have hv (k : Fin npos) : pf (Fin.natAdd nneg k.succ) ∈
        B.apartment.filtrationBlock x d (apos k) := by
      have h := hpf (Fin.natAdd nneg k.succ)
      rw [OrderedFixerFactorizationProof.orderedIntegralIndex_natAdd_succ] at h
      exact h
    have ht : pf (Fin.natAdd nneg 0) ∈ (B.depthTorusFiltration hT (DepthIndex.ord (d 0))).map
        (rationalPoints.map B.centralizer.j) := by
      have h := hpf (Fin.natAdd nneg 0)
      rw [OrderedFixerFactorizationProof.orderedIntegralIndex_natAdd_zero] at h
      rw [B.depthTorusFiltration_ord_of_nonneg hT (hdnn 0 (Or.inr rfl))]
      exact h
    have hmem := B.mul_mem_of_eq_orderedProduct_of_zero_ray hT x d g
      (fun a ha => hdnn a (Or.inl ha)) (fun a ha => hdg a (Or.inl ha)) hd0 hg0 hc hgc hgnc
      (hg2 c hc hgc) (hg2 (-c) hnc hgnc) ν' hcν' aneg apos hanegi haneg haposi hapos hpG hqG
      (fun j => pf (Fin.castAdd (npos + 1) j)) (pf (Fin.natAdd nneg 0))
      (fun k => pf (Fin.natAdd nneg k.succ)) hu ht hv (hmG.symm.trans hγ)
    rw [← hreorder]
    refine RootGroupFamily.mem_transport_mul_mul M.integralPointMap_injective
      (hrange _ (depthRootBlock_le_depthMoyPrasad B hT x _ hc))
      (hrange _ (depthTorusImage_le_depthMoyPrasad B hT x _))
      (hrange _ (depthRootBlock_le_depthMoyPrasad B hT x _ hnc)) ?_
    rw [hmG]
    exact hmem
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨s', hs', rfl⟩, rfl⟩
  have hsn : M.integralPointMap s ∈ ((Nn.integralPoints.map
      (rationalPoints.map (A.genericMap on)) : Subgroup (rationalPoints H)) :
        Set (rationalPoints H)) := by
    rw [← hblockn]
    exact hs
  have hsp : M.integralPointMap s' ∈ ((Np.integralPoints.map
      (rationalPoints.map (A.genericMap op)) : Subgroup (rationalPoints H)) :
        Set (rationalPoints H)) := by
    rw [← hblockp]
    exact hs'
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hsn
  obtain ⟨_, ⟨w', rfl⟩, hw'⟩ := hsp
  have hsw : s = rationalPoints.map ψn.hom w := M.integralPointMap_injective (by
    rw [ψn.integralPointMap_naturality, hw])
  have hsw' : s' = rationalPoints.map ψp.hom w' := M.integralPointMap_injective (by
    rw [ψp.integralPointMap_naturality, hw'])
  change M.reduction s * M.reduction s' ∈ _
  rw [hsw, hsw', ψn.reduction_naturality, ψp.reduction_naturality]
  exact map_mul_map_mem_rationalPointClosure ψn.specialFibreMap ψp.specialFibreMap Ω hΩ hS _ _

/-- The doubled-root term on the ray of `a` is the ray block of `2a` when `2a` is a root. -/
theorem depthDoubleFiltration_eq_depthRootBlock (B : MaximalUnramified.BuildingData F H)
    (x : B.Apartment) (f : characterLattice B.S → DepthIndex) {a : characterLattice B.S}
    (ha : a ∈ relativeRoots B.i) (h2a : 2 • a ∈ relativeRoots B.i) :
    B.depthDoubleFiltration x f a = B.depthRootBlock x f (2 • a) := by
  classical
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  have hR : HasRelativeRootSystem B.i :=
    relativeRootSystem (UnramifiedClosure F) H B.isConnectedReductive B.S B.i
      B.isMaximalSplitTorus
  have h4 : 2 • (2 • a) ∉ relativeRoots B.i := by
    rw [← mul_nsmul]
    exact hR.nsmul_not_mem_of_three_le (i := B.i) ha (by decide)
  simp only [MaximalUnramified.BuildingData.depthRootBlock,
    MaximalUnramified.BuildingData.depthDoubleFiltration, ite_eq_right h4, sup_bot_eq,
    ite_eq_left h2a]

set_option maxHeartbeats 6400000 in
/-- **Opposite-root exchange in the special fibre.** Let `d ≤ g` be concave and nonnegative on
`Φ ∪ {0}`, assume the cell factorization at `d`, and let `M` be a smooth model of `G(K)_{x,d}`.
For every root `c`, the transports to the special fibre of the blocks of `-c` and `c` at depth
`g` satisfy `T(U_{-c}) T(U_c) ⊆ closure (T(U_c) T(U_{-c}) T(Z_{g(0)}))`. -/
theorem transport_mul_subset_rationalPointClosure
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)
    (d g : characterLattice B.S → ℝ)
    (hdconc : KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (d b)))
    (hgconc : KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (g b)))
    (hdnn : ∀ a ∈ relativeRoots B.i ∪ {0}, 0 ≤ d a)
    (hdg : ∀ a ∈ relativeRoots B.i ∪ {0}, d a ≤ g a)
    (hcf : CellFactorizationAt B hT x d)
    (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H) (hM : M.IsSmooth)
    (hpts : M.integralPoints = B.depthMoyPrasad hT x (fun b => DepthIndex.ord (d b)))
    {c : characterLattice B.S} (hc : c ∈ relativeRoots B.i) :
    (RootGroupFamily.transport M.integralPointMap M.reduction
        (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) (-c)) :
          Set (rationalPoints M.specialFibre)) *
      RootGroupFamily.transport M.integralPointMap M.reduction
        (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) c) ⊆
    rationalPointClosure M.specialFibre
      ((RootGroupFamily.transport M.integralPointMap M.reduction
          (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) c) :
            Set (rationalPoints M.specialFibre)) *
        RootGroupFamily.transport M.integralPointMap M.reduction
          (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) (-c)) *
        RootGroupFamily.transport M.integralPointMap M.reduction
          (B.depthTorusImage hT (DepthIndex.ord (g 0)))) := by
  classical
  let : TopologicalSpace (rationalPoints M.specialFibre) :=
    LeviGluing.rationalTopology M.specialFibre
  have : SeparatelyContinuousMul (rationalPoints M.specialFibre) :=
    LeviGluing.rationalSeparatelyContinuousMul M.specialFibre
  have hcl (S : Set (rationalPoints M.specialFibre)) :
      closure S = rationalPointClosure M.specialFibre S :=
    LeviGluing.closure_eq_rationalPointClosure M.specialFibre S
  let f : characterLattice B.S → DepthIndex := fun b => DepthIndex.ord (g b)
  let T : Subgroup (rationalPoints H) → Subgroup (rationalPoints M.specialFibre) :=
    RootGroupFamily.transport M.integralPointMap M.reduction
  have hnc : -c ∈ relativeRoots B.i :=
    B.neg_mem_relativeRoots_of_hasOppositeFactorPairs B.hasOppositeFactorPairs ⟨c, hc⟩
  have hgnn : ∀ a ∈ relativeRoots B.i ∪ {0}, 0 ≤ g a := fun a ha =>
    (hdnn a ha).trans (hdg a ha)
  have hPg : B.depthMoyPrasad hT x f ≤ M.integralPoints := by
    rw [hpts]
    exact B.depthMoyPrasad_antitone hT x (hdnn 0 (Or.inr rfl)) hdg
  have hrange {S : Subgroup (rationalPoints H)} (hS : S ≤ B.depthMoyPrasad hT x f) :
      S ≤ M.integralPointMap.range :=
    hS.trans hPg
  have hblockR {e : characterLattice B.S} (he : e ∈ relativeRoots B.i) :
      B.depthRootBlock x f e ≤ M.integralPointMap.range :=
    hrange (depthRootBlock_le_depthMoyPrasad B hT x f he)
  have hZR : B.depthTorusImage hT (f 0) ≤ M.integralPointMap.range :=
    hrange (depthTorusImage_le_depthMoyPrasad B hT x f)
  have hZn (e : characterLattice B.S) :
      T (B.depthTorusImage hT (f 0)) ≤
        Subgroup.normalizer (T (B.depthRootBlock x f e) : Set (rationalPoints M.specialFibre)) :=
    RootGroupFamily.transport_le_normalizer
      (B.depthTorusImage_le_normalizer_depthRootBlock hT _ x _ e)
  have hreorder (e e' : characterLattice B.S) :
      (T (B.depthRootBlock x f e) : Set (rationalPoints M.specialFibre)) *
          T (B.depthTorusImage hT (f 0)) * T (B.depthRootBlock x f e') =
        (T (B.depthRootBlock x f e) : Set (rationalPoints M.specialFibre)) *
          T (B.depthRootBlock x f e') * T (B.depthTorusImage hT (f 0)) := by
    rw [mul_assoc, Subgroup.set_mul_normalizer_comm _ _ (hZn e'), ← mul_assoc]
  by_cases hsum : g c + g (-c) = 0
  · exact transport_mul_subset_rationalPointClosure_of_zero_ray B hT x d g hdconc hgconc
      hdnn hdg hcf M hM hpts hc hsum
  have hray : 0 < f (-c) + f (-(-c)) := by
    have h : 0 < g (-c) + g c := by
      rcases (add_nonneg (hgnn (-c) (Or.inl hnc)) (hgnn c (Or.inl hc))).lt_or_eq with h | h
      · exact h
      · exact (hsum (by linarith)).elim
    rw [neg_neg]
    change DepthIndex.ord 0 < DepthIndex.ord (g (-c)) + DepthIndex.ord (g c)
    rw [DepthIndex.ord_add_ord]
    exact DepthIndex.ord_lt_ord.mpr h
  have hnnc : -(-c) = c := neg_neg c
  by_cases hdouble : 2 • (-c) ∈ relativeRoots B.i → 0 < f (2 • (-c)) + f (-(2 • (-c)))
  · -- exact exchange of the blocks
    have hex := B.depthRootBlock_mul_opposite_subset_of_pos hT x hgconc hnc hray hdouble
    rw [hnnc] at hex
    have htr := RootGroupFamily.transport_mul_subset (red := M.reduction)
      M.integralPointMap_injective (hblockR hc) hZR (hblockR hnc) hex
    exact htr.trans ((hreorder c (-c)).subset.trans (subset_rationalPointClosure _))
  · -- the doubled pair has depth sum zero: exchange up to closure
    rw [not_imp, not_lt] at hdouble
    obtain ⟨h2nc, hle⟩ := hdouble
    have h2c : 2 • c ∈ relativeRoots B.i := by
      have h := B.neg_mem_relativeRoots_of_hasOppositeFactorPairs B.hasOppositeFactorPairs
        ⟨_, h2nc⟩
      simpa only [smul_neg, neg_neg] using h
    have h2nc' : (2 : ℕ) • (-c) = -((2 : ℕ) • c) := smul_neg 2 c
    have hsum2 : g (2 • c) + g (-(2 • c)) = 0 := by
      have h1 : g (2 • (-c)) + g (-(2 • (-c))) ≤ 0 := by
        change DepthIndex.ord (g (2 • (-c))) + DepthIndex.ord (g (-(2 • (-c)))) ≤
          DepthIndex.ord 0 at hle
        rwa [DepthIndex.ord_add_ord, DepthIndex.ord_le_ord] at hle
      rw [h2nc', neg_neg] at h1
      have hm2 : -(2 • c) ∈ relativeRoots B.i := h2nc' ▸ h2nc
      linarith [hgnn _ (Or.inl h2c), hgnn _ (Or.inl hm2)]
    have hzero2 := transport_mul_subset_rationalPointClosure_of_zero_ray B hT x d g hdconc
      hgconc hdnn hdg hcf M hM hpts h2c hsum2
    -- the constituents
    let Aₙ := T (B.apartment.depthFiltration x (-c) (f (-c)))
    let Bₙ := T (B.depthDoubleFiltration x f (-c))
    let Cₚ := T (B.apartment.depthFiltration x c (f c))
    let Dₚ := T (B.depthDoubleFiltration x f c)
    have hBₙ : B.depthDoubleFiltration x f (-c) = B.depthRootBlock x f (-(2 • c)) := by
      rw [← h2nc']
      exact depthDoubleFiltration_eq_depthRootBlock B x f hnc h2nc
    have hDₚ : B.depthDoubleFiltration x f c = B.depthRootBlock x f (2 • c) :=
      depthDoubleFiltration_eq_depthRootBlock B x f hc h2c
    have hfR (e : characterLattice B.S) (he : e ∈ relativeRoots B.i) :
        B.apartment.depthFiltration x e (f e) ≤ M.integralPointMap.range :=
      (le_sup_left : _ ≤ B.depthRootBlock x f e).trans (hblockR he)
    have hdR (e : characterLattice B.S) (he : e ∈ relativeRoots B.i) :
        B.depthDoubleFiltration x f e ≤ M.integralPointMap.range :=
      (le_sup_right : _ ≤ B.depthRootBlock x f e).trans (hblockR he)
    have hP : (T (B.depthRootBlock x f (-c)) : Set (rationalPoints M.specialFibre)) =
        (Aₙ : Set (rationalPoints M.specialFibre)) * Bₙ :=
      RootGroupFamily.coe_transport_eq_mul M.integralPointMap_injective
        (B.coe_depthRootBlock_eq_mul x f hnc) (hfR _ hnc) (hdR _ hnc)
    have hQ : (T (B.depthRootBlock x f c) : Set (rationalPoints M.specialFibre)) =
        (Cₚ : Set (rationalPoints M.specialFibre)) * Dₚ :=
      RootGroupFamily.coe_transport_eq_mul M.integralPointMap_injective
        (B.coe_depthRootBlock_eq_mul x f hc) (hfR _ hc) (hdR _ hc)
    have hAC : (Aₙ : Set (rationalPoints M.specialFibre)) * Cₚ ⊆
        closure ((Cₚ : Set (rationalPoints M.specialFibre)) * T (B.depthTorusImage hT (f 0)) *
          Aₙ) := by
      have h := B.depthFiltration_mul_opposite_subset_of_pos hT x hgconc hnc
        (by rwa [hnnc]) hray
      rw [hnnc] at h
      exact (RootGroupFamily.transport_mul_subset (red := M.reduction)
        M.integralPointMap_injective (hfR _ hc) hZR (hfR _ hnc) h).trans subset_closure
    have hBC : (Bₙ : Set (rationalPoints M.specialFibre)) * Cₚ ⊆
        closure ((Cₚ : Set (rationalPoints M.specialFibre)) * T (B.depthTorusImage hT (f 0)) *
          T (B.depthRootBlock x f (-c))) := by
      have h := B.depthDoubleFiltration_mul_opposite_subset_of_pos hT x hgconc hnc
        (by rwa [hnnc]) hray
      rw [hnnc] at h
      exact (RootGroupFamily.transport_mul_subset (red := M.reduction)
        M.integralPointMap_injective (hfR _ hc) hZR (hblockR hnc) h).trans subset_closure
    have hAD : (Aₙ : Set (rationalPoints M.specialFibre)) * Dₚ ⊆
        closure ((T (B.depthRootBlock x f c) : Set (rationalPoints M.specialFibre)) *
          T (B.depthTorusImage hT (f 0)) * Aₙ) := by
      have h := B.depthFiltration_mul_opposite_double_subset_of_pos hT x hgconc hnc
        (by rwa [hnnc]) hray
      rw [hnnc] at h
      exact (RootGroupFamily.transport_mul_subset (red := M.reduction)
        M.integralPointMap_injective (hblockR hc) hZR (hfR _ hnc) h).trans subset_closure
    have hBD : (Bₙ : Set (rationalPoints M.specialFibre)) * Dₚ ⊆
        closure ((Dₚ : Set (rationalPoints M.specialFibre)) * T (B.depthTorusImage hT (f 0)) *
          Bₙ) := by
      change (T (B.depthDoubleFiltration x f (-c)) : Set (rationalPoints M.specialFibre)) *
          T (B.depthDoubleFiltration x f c) ⊆
        closure ((T (B.depthDoubleFiltration x f c) : Set (rationalPoints M.specialFibre)) *
          T (B.depthTorusImage hT (f 0)) * T (B.depthDoubleFiltration x f (-c)))
      rw [hBₙ, hDₚ, hreorder, hcl]
      exact hzero2
    have hmain := twoFactorBlockExchange_closure Aₙ Bₙ Cₚ Dₚ
      (T (B.depthRootBlock x f (-c))) (T (B.depthRootBlock x f c))
      (T (B.depthTorusImage hT (f 0))) hP hQ
      (RootGroupFamily.transport_mono le_sup_left) (RootGroupFamily.transport_mono le_sup_right)
      (RootGroupFamily.transport_mono le_sup_left) (hZn (-c)) (hZn c) hAC hBC hAD hBD
    exact hmain.trans (((congrArg closure (hreorder c (-c))).trans (hcl _)).subset)

end Langlands.BruhatTits.IntegralModels

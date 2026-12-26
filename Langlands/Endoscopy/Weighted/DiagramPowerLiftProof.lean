import Langlands.Endoscopy.Weighted.DiagramPowerLift
import Langlands.Endoscopy.Weighted.DiagramFixedIsogenyProof
import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Langlands.GroupScheme.GaloisPointDescent
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # A rational lift through the neutral fixed torus: proof -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u v

namespace DiagramPowerLiftProof

/-- For `m` prime to `p` there is an exponent `e < m` with `m ∣ 1 + e p^n`. -/
theorem exists_exponent {p m : ℕ} (hm : 0 < m) (hp : p.Coprime m) (n : ℕ) :
    ∃ e < m, m ∣ 1 + e * p ^ n := by
  have : NeZero m := ⟨hm.ne'⟩
  have hc : (p ^ n).Coprime m := Nat.Coprime.pow_left n hp
  set v := ZMod.unitOfCoprime (p ^ n) hc
  refine ⟨(-((v⁻¹ : (ZMod m)ˣ) : ZMod m)).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hv : (p : ZMod m) ^ n = (v : ZMod m) := by
    rw [ZMod.coe_unitOfCoprime, Nat.cast_pow]
  rw [hv, neg_mul, Units.inv_mul, add_neg_cancel]

/-- In a Hausdorff topological group, a topologically `p`-unipotent element with
compact cyclic closure has an `m`-th root in that closure for every `m` prime to `p`. -/
theorem exists_root_mem_closure {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {p m : ℕ} (hm : 0 < m) (hp : p.Coprime m) (u : G)
    (hc : IsCompact (closure (Subgroup.zpowers u : Set G)))
    (hu : Tendsto (fun n : ℕ => u ^ (p ^ n)) atTop (𝓝 1)) :
    ∃ t ∈ closure (Subgroup.zpowers u : Set G), t ^ m = u := by
  choose e he hd using exists_exponent hm hp
  choose k hk using hd
  let s : ℕ → G := fun n => u ^ k n
  have hs : ∀ n, s n ∈ closure (Subgroup.zpowers u : Set G) := fun n =>
    subset_closure (Subgroup.npow_mem_zpowers u (k n))
  have hpow : ∀ n, s n ^ m = u * (u ^ (p ^ n)) ^ e n := by
    intro n
    simp only [s]
    rw [← pow_mul, mul_comm (k n) m, ← hk n, pow_add, pow_one, mul_comm (e n), pow_mul]
  have h1 : Tendsto (fun n => (u ^ (p ^ n)) ^ e n) atTop (𝓝 1) := by
    refine Filter.tendsto_def.2 fun V hV => ?_
    have hall : ∀ᶠ n in atTop, ∀ j ∈ Finset.range m, (u ^ (p ^ n)) ^ j ∈ V := by
      rw [eventually_all_finset]
      intro j _
      have hj : Tendsto (fun n => (u ^ (p ^ n)) ^ j) atTop (𝓝 1) := by
        simpa only [one_pow] using hu.pow j
      exact hj hV
    filter_upwards [hall] with n hn
    exact hn (e n) (Finset.mem_range.mpr (he n))
  have hlim : Tendsto (fun n => s n ^ m) atTop (𝓝 u) := by
    have h2 := (tendsto_const_nhds (x := u)).mul h1
    rw [mul_one] at h2
    simpa only [hpow] using h2
  obtain ⟨t, ht, hcl⟩ := hc.exists_mapClusterPt (f := atTop) (u := s)
    (tendsto_principal.mpr (Eventually.of_forall hs))
  refine ⟨t, ht, ?_⟩
  have h3 : MapClusterPt (t ^ m) atTop (fun n => s n ^ m) :=
    hcl.continuousAt_comp (f := fun x : G => x ^ m) (continuous_pow m).continuousAt
  exact eq_of_nhds_neBot (h3.clusterPt.neBot.mono (inf_le_inf_left _ hlim))

/-- Multiples of a homomorphism of commutative group schemes are pointwise powers. -/
theorem groupHom_nsmul_hom {S : Scheme.{u}} {A B : CommGroupScheme S} (f : A ⟶ B) (k : ℕ) :
    (CommGroupScheme.groupHom (k • f)).hom.hom = (CommGroupScheme.groupHom f).hom.hom ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [succ_nsmul, pow_succ]
    change (CommGroupScheme.groupHom (k • f)).hom.hom * (CommGroupScheme.groupHom f).hom.hom = _
    rw [ih]

/-- Galois automorphisms are continuous for the spectral-norm topology. -/
theorem continuous_galois (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F) :
    @Continuous _ _ (LocalGalois.Separable.sepClosureTopology F)
      (LocalGalois.Separable.sepClosureTopology F) σ := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : NontriviallyNormedField (SeparableClosure F) :=
    LocalGalois.Separable.sepClosureNormedField F
  have h : Isometry (σ : SeparableClosure F → SeparableClosure F) :=
    AddMonoidHomClass.isometry_of_norm σ fun x => by
      change (LocalGalois.Separable.sepClosureNormedField F).norm (σ x) =
        (LocalGalois.Separable.sepClosureNormedField F).norm x
      rw [LocalGalois.Separable.sepClosureNormedField_norm,
        LocalGalois.Separable.sepClosureNormedField_norm]
      exact (spectralNorm_eq_of_equiv σ x).symm
  exact h.continuous

end DiagramPowerLiftProof

open DiagramPowerLiftProof in
/-- The `m`-th root lies in the closed image of the torus and is Galois fixed, so the
norm inverse `r` of the fixed-to-quotient isogeny carries it to the required lift. -/
theorem diagramPowerLift : DiagramPowerLiftStatement.{u} := by
  intro F _ _ _ _ _ H hH S U W b β w π hb hS hW hw A Γ hq m hm hp hβ u₀ hu₀ hfix hcpt htop
  let : TopologicalSpace A := LocalGalois.Separable.sepClosureTopology F
  let : NontriviallyNormedField (SeparableClosure F) :=
    LocalGalois.Separable.sepClosureNormedField F
  have : IsTopologicalRing A := (inferInstance : IsTopologicalRing (SeparableClosure F))
  have : T2Space A := (inferInstance : T2Space (SeparableClosure F))
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have hU : IsTorus U.toGrp := hb.1
  have : IsAffineHom U.toGrp.X.hom := hU.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine U.toGrp.X.left := isAffine_of_isAffineHom U.toGrp.X.hom
  have : IsAffineHom S.toGrp.X.hom := hS.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffineHom W.toGrp.X.hom := hW.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsClosedImmersion b.hom.hom.left := hb.2.1
  let : TopologicalSpace (H.affinePoints A) := H.affinePointsTopologicalSpace A
  let : TopologicalSpace (affinePoints U.toGrp A) := affinePointsTopologicalSpace U.toGrp A
  have : IsTopologicalGroup (H.affinePoints A) := H.affinePointsIsTopologicalGroup A
  have : T2Space (H.affinePoints A) := H.affinePointsT2Space A
  -- the root in the cyclic closure
  obtain ⟨t, ht, htm⟩ := exists_root_mem_closure hm hp u₀ hcpt htop
  refine ⟨⟨t, ht, htm⟩, ?_⟩
  -- the cyclic closure lies in the closed image of the torus
  have hemb := isClosedEmbedding_affinePointsTarget U.toGrp H A b
  have hsub : (Subgroup.zpowers u₀ : Set (H.affinePoints A)) ⊆
      (affinePointsTarget U.toGrp b A).range :=
    (Subgroup.zpowers_le (H := (affinePointsTarget U.toGrp b A).range)).mpr hu₀
  have hclosed : IsClosed ((affinePointsTarget U.toGrp b A).range : Set (H.affinePoints A)) := by
    rw [MonoidHom.coe_range]
    exact hemb.isClosed_range
  obtain ⟨t', rfl⟩ := closure_minimal hsub hclosed ht
  -- Galois equivariance of homomorphisms on points
  have hequi : ∀ {G K : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ K) (σ : Γ)
      (x : G.affinePoints A), σ • affinePointsTarget G f A x = affinePointsTarget G f A (σ • x) :=
    fun {G K} f σ x =>
      DFunLike.congr_fun (G.affinePointsTarget_naturality f (CommAlgCat.ofHom σ.toAlgHom)) x
  -- the closure is Galois fixed
  have hfixt : ∀ σ : Γ,
      σ • affinePointsTarget U.toGrp b A t' = affinePointsTarget U.toGrp b A t' := by
    intro σ
    have hσ : Continuous (fun x : H.affinePoints A => σ • x) :=
      H.continuous_affinePointMap (CommAlgCat.ofHom σ.toAlgHom) (continuous_galois F σ)
    have hcl : IsClosed {x : H.affinePoints A | σ • x = x} := isClosed_eq hσ continuous_id
    have hsub' : (Subgroup.zpowers u₀ : Set (H.affinePoints A)) ⊆ {x | σ • x = x} := by
      intro x hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      change σ • u₀ ^ k = u₀ ^ k
      rw [smul_zpow', hfix σ]
    exact closure_minimal hsub' hcl ht
  have hfix' : ∀ σ : Γ, σ • t' = t' := by
    intro σ
    apply hemb.injective
    rw [← hequi, hfixt σ]
  -- the norm inverse
  obtain ⟨N⟩ := diagramFixedIsogeny hS hU hW β m hm hβ w π hw hq
  refine ⟨affinePointsTarget U.toGrp N.r A t', fun σ => ?_, ?_⟩
  · rw [hequi, hfix' σ]
  · rw [← htm, ← map_pow]
    have h1 : N.r ≫ w ≫ π ≫ b = CommGroupScheme.groupHom (m • 𝟙 U) ≫ b := by
      rw [← N.right]
      simp only [Category.assoc]
    have h2 : t' ^ m = t' ≫ (CommGroupScheme.groupHom (m • 𝟙 U)).hom.hom := by
      rw [groupHom_nsmul_hom, MonObj.comp_pow]
      rfl
    simp only [affinePointsTarget_apply, h2]
    simp only [← Grp.comp_hom_hom, Category.assoc, h1]

end Langlands.Endoscopy.Weighted

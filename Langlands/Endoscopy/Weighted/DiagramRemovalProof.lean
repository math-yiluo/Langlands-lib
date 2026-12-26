import Langlands.Endoscopy.Weighted.DiagramRemoval
import Langlands.Endoscopy.Weighted.DiagramCompactnessProof
import Langlands.Endoscopy.Weighted.DiagramPowerLiftProof
import Langlands.Endoscopy.Weighted.DiagramGeometricClassProof
import Langlands.Endoscopy.Weighted.DiagramTorsionCoordinateProof
import Langlands.Endoscopy.Weighted.UnramifiedTwistAlignmentProof

/-! # Proof of the removal of the unipotent factor of a rational diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Pointwise

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison

universe u v

namespace DiagramRemovalProof

open DiagramGeometricClassProof

section Abstract

/-- Removing a commuting factor of finite order from an element with compact cyclic
closure keeps the cyclic closure compact. -/
theorem isCompactElement_of_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {gamma u ε : G} (hγ : gamma = u * ε)
    (hc : Commute u ε) (hcpt : IsCompactElement gamma) {n : ℕ} (hn : 0 < n)
    (hεn : ε ^ n = 1) : IsCompactElement u := by
  have hfo : IsOfFinOrder ε := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hεn⟩
  have : Finite (Subgroup.zpowers ε) := finite_zpowers.mpr hfo
  have hfin : (Subgroup.zpowers ε : Set G).Finite := Set.toFinite _
  have hK : IsCompact (closure (Subgroup.zpowers gamma : Set G) * (Subgroup.zpowers ε : Set G)) :=
    hcpt.mul hfin.isCompact
  have hsub : (Subgroup.zpowers u : Set G) ⊆
      closure (Subgroup.zpowers gamma : Set G) * (Subgroup.zpowers ε : Set G) := by
    rintro _ ⟨k, rfl⟩
    have hge : Commute gamma ε⁻¹ := by
      rw [hγ]
      exact (hc.mul_left (Commute.refl ε)).inv_right
    have hu : u = gamma * ε⁻¹ := by rw [hγ, mul_inv_cancel_right]
    refine ⟨gamma ^ k, subset_closure ⟨k, rfl⟩, ε⁻¹ ^ k, ⟨-k, ?_⟩, ?_⟩
    · simp [zpow_neg]
    · simp only [hu, hge.mul_zpow]
  exact hK.of_isClosed_subset isClosed_closure
    (closure_minimal hsub hK.isClosed)

end Abstract

section Period

variable {F : Type u} [Field F]

/-- An automorphism of a closed subtorus restricting a twist of finite order has
the same finite order. -/
theorem pow_eq_one_of_restrict {G : GroupScheme (Spec (CommRingCat.of F))}
    {S₁ S₀ : CommGroupScheme (Spec (CommRingCat.of F))} (f : S₁ ≅ S₀) (s₀ : S₀.toGrp ⟶ G)
    (hs₀ : IsClosedSubgroup s₀) (θ : Aut G) (β : Aut S₁.toGrp)
    (h : (CommGroupScheme.groupHom f.hom ≫ s₀) ≫ θ.asIso.hom =
      β.asIso.hom ≫ CommGroupScheme.groupHom f.hom ≫ s₀)
    {n : ℕ} (hθ : θ ^ n = 1) : β ^ n = 1 := by
  set k := CommGroupScheme.groupHom f.hom ≫ s₀ with hk
  have hpow : ∀ m : ℕ, k ≫ (θ ^ m).asIso.hom = (β ^ m).asIso.hom ≫ k := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero]
      exact (Category.comp_id k).trans (Category.id_comp k).symm
    | succ m ih =>
      rw [pow_succ, pow_succ, Aut.mul_asIso, Aut.mul_asIso, Iso.trans_hom, Iso.trans_hom,
        ← Category.assoc, h, Category.assoc, ih, Category.assoc]
  have e : (β ^ n).asIso.hom ≫ k = 𝟙 _ ≫ k := by
    rw [← hpow, hθ, Category.id_comp]
    exact Category.comp_id k
  have e' := congrArg (fun g => g.hom.hom) e
  simp only [hk, Grp.comp_hom_hom, Grp.id_hom_hom] at e'
  have : Mono s₀.hom.hom := hs₀.mono_overHom
  have e'' : (β ^ n).asIso.hom.hom.hom ≫ (CommGroupScheme.groupHom f.hom).hom.hom =
      𝟙 _ ≫ (CommGroupScheme.groupHom f.hom).hom.hom := by
    rw [← cancel_mono s₀.hom.hom, Category.assoc, Category.assoc]
    exact e'
  have hfi : (CommGroupScheme.groupHom f.hom).hom.hom ≫ (CommGroupScheme.groupHom f.inv).hom.hom =
      𝟙 _ := by
    rw [← Grp.comp_hom_hom]
    exact congrArg (fun g => (CommGroupScheme.groupHom g).hom.hom) f.hom_inv_id
  have e3 := congrArg (· ≫ (CommGroupScheme.groupHom f.inv).hom.hom) e''
  simp only [Category.assoc, hfi, Category.comp_id, Category.id_comp] at e3
  apply Aut.ext
  apply Iso.ext
  apply Grp.hom_ext
  exact e3

end Period

section Diagram

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}

/-- The geometric origin twists by `θ` on the right. -/
theorem right_origin (O : DiagramOrigin Z B) (g : D.G.affinePoints 𝔸) :
    B.right O.δ g = B.left (D.G.affinePointsTarget D.θ.asIso.hom 𝔸 g) O.δ := by
  have h1 : B.left (B.ad O.δ g) O.δ = B.right O.δ g := (B.chart O.δ).apply_symm_apply _
  have h2 : B.ad O.δ g = D.G.affinePointsTarget D.θ.asIso.hom 𝔸 g :=
    DFunLike.congr_fun O.action g
  rw [← h1, h2]

/-- Points of the simply connected cover of the fixed group are fixed by `θ`. -/
theorem theta_cover (n : D.C.affinePoints 𝔸) :
    D.G.affinePointsTarget D.θ.asIso.hom 𝔸 (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 n) =
      D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 n := by
  have e : (D.p ≫ D.i ≫ D.incl) ≫ D.θ.asIso.hom = D.p ≫ D.i ≫ D.incl := by
    rw [Category.assoc, Category.assoc, D.neutral.comp_eq]
  rw [← affinePointsTarget_comp, e]

/-- On geometric points, the base change of the first transport is the transport. -/
theorem first_points (P : DiagramFrame D) (y : affinePoints P.S.toGrp 𝔸) :
    diagramExtensionPoints (G := P.S.toGrp) (H := P.S₀.toGrp)
        (CommGroupScheme.groupHom
          ((CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).mapIso P.f).hom) y =
      affinePointsTarget P.S.toGrp (CommGroupScheme.groupHom P.f.hom) 𝔸 y :=
  DiagramTorsionCoordinate.ext_baseChange _ y

/-- The composite quotient on geometric points, through the reference tori. -/
theorem pi_points (P : DiagramFrame D) (a : affinePoints P.S.toGrp 𝔸) :
    affinePointsTarget P.S.toGrp P.π 𝔸 a =
      diagramExtensionPoints (G := D.U.toGrp) (H := P.U.toGrp) (CommGroupScheme.groupHom P.d.inv)
        (diagramExtensionPoints D.ξ
          (diagramExtensionPoints (G := P.S₀.toGrp) (H := D.T.toGrp)
            (CommGroupScheme.groupHom P.c.hom)
            (affinePointsTarget P.S.toGrp (CommGroupScheme.groupHom P.f.hom) 𝔸 a))) := by
  have e : diagramExtensionPoints (G := P.S.toGrp) (H := P.U.toGrp)
      ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map P.π) a =
      diagramExtensionPoints (G := P.S.toGrp) (H := P.U.toGrp)
        ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map
            (CommGroupScheme.groupHom P.f.hom) ≫
          CommGroupScheme.groupHom P.c.hom ≫ D.ξ ≫ CommGroupScheme.groupHom P.d.inv) a :=
    congrArg (fun f => diagramExtensionPoints (G := P.S.toGrp) (H := P.U.toGrp) f a) P.compare
  have e1 := DiagramTorsionCoordinate.ext_comp (G := P.S.toGrp) (H := P.S₀.toGrp)
    (L := P.U.toGrp)
    ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map
      (CommGroupScheme.groupHom P.f.hom))
    (CommGroupScheme.groupHom P.c.hom ≫ D.ξ ≫ CommGroupScheme.groupHom P.d.inv) a
  have e2 := DiagramTorsionCoordinate.ext_comp (G := P.S₀.toGrp) (H := D.T.toGrp)
    (L := P.U.toGrp) (CommGroupScheme.groupHom P.c.hom) (D.ξ ≫ CommGroupScheme.groupHom P.d.inv)
    (affinePointsTarget P.S.toGrp (CommGroupScheme.groupHom P.f.hom) 𝔸 a)
  have e3 := DiagramTorsionCoordinate.ext_comp (G := D.T.toGrp) (H := D.U.toGrp)
    (L := P.U.toGrp) D.ξ (CommGroupScheme.groupHom P.d.inv)
    (diagramExtensionPoints (G := P.S₀.toGrp) (H := D.T.toGrp) (CommGroupScheme.groupHom P.c.hom)
      (affinePointsTarget P.S.toGrp (CommGroupScheme.groupHom P.f.hom) 𝔸 a))
  rw [DiagramTorsionCoordinate.ext_baseChange] at e e1
  exact e.trans (e1.trans (e2.trans e3))

/-- A twisted point joined to `gamma` by a rational diagram satisfies the geometric
torus equation in the reference pinning. -/
theorem geometricPair_of_joins (P : DiagramFrame D) (O : DiagramOrigin Z B)
    (gamma : D.H.affinePoints 𝔸) (δ : X) (hJ : P.Joins O gamma δ) : O.GeometricPair gamma δ := by
  obtain ⟨-, -, a, hδ, hγ⟩ := hJ
  rw [affinePointsTarget_comp (CommGroupScheme.groupHom P.f.hom) P.s₀ a] at hδ
  rw [affinePointsTarget_comp P.π P.b a] at hγ
  have hc := DiagramTorsionCoordinate.conjugatesTori_apply P.second
    (affinePointsTarget P.S.toGrp (CommGroupScheme.groupHom P.f.hom) 𝔸 a)
  have hd := DiagramTorsionCoordinate.conjugatesTori_apply P.endoscopic
    (affinePointsTarget P.S.toGrp P.π 𝔸 a)
  rw [pi_points P a, DiagramTorsionCoordinate.ext_hom_inv, ← pi_points P a] at hd
  have hθ := theta_cover P.g₀
  set fa := affinePointsTarget P.S.toGrp (CommGroupScheme.groupHom P.f.hom) 𝔸 a with hfa
  set a' := diagramExtensionPoints (G := P.S₀.toGrp) (H := D.T.toGrp)
    (CommGroupScheme.groupHom P.c.hom) fa with ha'
  set g₀ := D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 P.g₀ with hg₀
  set g₁ := P.Gsc.affinePointsTarget (P.l ≫ P.j) 𝔸 P.g₁ with hg₁
  set h' := D.Hsc.affinePointsTarget (D.l ≫ D.j) 𝔸 P.h with hh'
  refine ⟨a', g₀ * g₁, h'⁻¹, ?_, ?_⟩
  · rw [hδ, TwistedSpace.conj_mul]
    congr 1
    rw [conj_left B (right_origin O), hθ, hc]
    congr 1
    group
  · rw [hγ, MulAut.conj_apply, hd]
    group

/-- The removal statement follows from the rational power lift through the neutral
fixed torus. -/
theorem diagramRemoval_of (hP : DiagramPowerLiftStatement.{u}) :
    DiagramRemovalStatement.{u, v} := by
  intro F _ _ _ _ _ D Z X A Γ B O gamma
  refine ⟨fun P δ hJ => geometricPair_of_joins P O gamma δ hJ, ?_⟩
  intro u₀ ε hγ hcomm hcpt hcent hfix hunip htors
  let _ : TopologicalSpace A := LocalGalois.Separable.sepClosureTopology F
  let _ : TopologicalSpace (D.H.affinePoints A) := D.H.affinePointsTopologicalSpace A
  have hA2 : T2Space A := by
    let _ := LocalGalois.Separable.sepClosureNormedField F; exact inferInstance
  have hAr : IsTopologicalRing A := by
    let _ := LocalGalois.Separable.sepClosureNormedField F; exact inferInstance
  have : IsAffineHom D.H.X.hom := D.redH.isAffineHom
  have : IsAffine D.H.X.left := isAffine_of_isAffineHom D.H.X.hom
  have : T2Space (D.H.affinePoints A) := affinePointsT2Space D.H A
  have : IsTopologicalGroup (D.H.affinePoints A) := affinePointsIsTopologicalGroup D.H A
  have : Infinite (SeparableClosure F) := infinite_separableClosure
  have hu₀cpt : IsCompactElement u₀ := by
    obtain ⟨nε, hnε, -, hεn⟩ := htors
    exact isCompactElement_of_mul hγ hcomm hcpt hnε hεn
  have hε : ε = u₀⁻¹ * gamma := by rw [hγ, inv_mul_cancel_left]
  have key : ∀ (P : DiagramFrame D) δ, P.Joins O gamma δ →
      ∃ x : affinePoints P.W.toGrp A, (∀ σ : Γ, σ • x = x) ∧
        affinePointsTarget P.W.toGrp (P.w ≫ P.π ≫ P.b) A x = u₀ ∧
        let eta := B.left (affinePointsTarget P.W.toGrp (P.w ≫ P.s) A x)⁻¹ δ
        P.Joins O ε eta ∧ DiagramTorsion (residueChar F) (diagramTwistedCoordinate B O.δ eta) := by
    intro P δ hJ
    obtain ⟨hratγ, hratδ, a, hδ, hγa⟩ := hJ
    -- `u₀` lies in the endoscopic torus of the frame.
    have hcb : ∀ z, u₀ * affinePointsTarget P.U.toGrp P.b A z =
        affinePointsTarget P.U.toGrp P.b A z * u₀ := by
      intro z
      have h1 : u₀ ∈ Subgroup.centralizer ({gamma} : Set (D.H.affinePoints A)) := by
        rw [Subgroup.mem_centralizer_iff]
        rintro _ rfl
        rw [hγ, mul_assoc, ← hcomm.eq]
      have h2 : affinePointsTarget P.U.toGrp P.b A z ∈
          Subgroup.centralizer ({gamma} : Set (D.H.affinePoints A)) := by
        rw [Subgroup.mem_centralizer_iff]
        rintro _ rfl
        rw [hγa, affinePointsTarget_comp P.π P.b a, ← map_mul, ← map_mul, points_mul_comm P.U]
      exact congrArg Subtype.val (hcent.is_comm.comm ⟨u₀, h1⟩ ⟨_, h2⟩)
    have hu₀ := mem_range_of_commute D.redH P.b P.maxU u₀ hcb
    -- The twist of the frame has finite order prime to `p`.
    obtain ⟨n, hn, hpn, hθn⟩ := O.tame
    have hβ : P.β ^ n = 1 :=
      pow_eq_one_of_restrict P.f P.s₀ P.maxS₀.2.1 D.θ P.β P.restrict hθn
    obtain ⟨-, x, hxfix, hxu⟩ := hP D.redH P.b P.β P.w P.π P.maxU P.maxS.1 P.torus P.fixed
      P.quotient n hn hpn hβ u₀ hu₀ hfix hu₀cpt hunip
    refine ⟨x, hxfix, hxu, ?_⟩
    intro eta
    set v := affinePointsTarget P.W.toGrp (P.w ≫ P.s) A x with hv
    have hvs : v = affinePointsTarget P.S.toGrp P.s (CommAlgCat.of F (SeparableClosure F))
        (affinePointsTarget P.W.toGrp P.w A x) :=
      affinePointsTarget_comp _ _ _
    have hvfix (σ : Γ) : σ • v = v := by
      rw [hv, ← UnramifiedTwistAlignment.equivariant, hxfix σ]
    have hJε : P.Joins O ε eta := by
      refine ⟨?_, ?_, (affinePointsTarget P.W.toGrp P.w A x)⁻¹ * a, ?_, ?_⟩
      · intro σ
        have hzc := Subgroup.mem_center_iff.mp (Z.centerH σ) u₀⁻¹
        rw [hε, smul_mul', smul_inv', hfix σ, hratγ σ, ← mul_assoc, ← mul_assoc, hzc]
      · have hy : (B.chart O.δ).symm eta = v⁻¹ * (B.chart O.δ).symm δ := by
          rw [Equiv.symm_apply_eq]
          change B.left v⁻¹ δ = B.left (v⁻¹ * (B.chart O.δ).symm δ) O.δ
          rw [B.mul_left]
          change B.left v⁻¹ δ = B.left v⁻¹ (B.chart O.δ ((B.chart O.δ).symm δ))
          rw [Equiv.apply_symm_apply]
        intro σ
        have hzc := Subgroup.mem_center_iff.mp (Z.center σ) v⁻¹
        rw [hy, smul_mul', smul_inv', hvfix σ, hratδ σ, ← mul_assoc, ← mul_assoc, hzc]
      · have hf := DiagramTorsionCoordinate.conjugatesTori_apply P.first
          (affinePointsTarget P.W.toGrp P.w A x)
        rw [first_points] at hf
        change B.left v⁻¹ δ = _
        rw [hδ, left_conj, ← B.mul_left]
        congr 2
        rw [map_mul, map_inv, affinePointsTarget_comp (CommGroupScheme.groupHom P.f.hom) P.s₀,
          affinePointsTarget_comp (CommGroupScheme.groupHom P.f.hom) P.s₀, hf, hvs]
        group
      · rw [map_mul, map_inv, ← hγa, ← affinePointsTarget_comp P.w (P.π ≫ P.b) x, hxu]
        exact hε
    refine ⟨hJε, ?_⟩
    have hc := diagramCompactness.{u, v, 0, 0} O ε eta (geometricPair_of_joins P O ε eta hJε)
    exact hc.2.1.mpr htors
  refine ⟨key, fun he => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro δ ⟨P, hJ⟩
  obtain ⟨x, -, -, hJε, -⟩ := key P δ hJ
  have hmem : B.left (affinePointsTarget P.W.toGrp (P.w ≫ P.s) A x)⁻¹ δ ∈ O.diagramLocus ε :=
    ⟨P, hJε⟩
  rw [he] at hmem
  exact hmem

end Diagram

end DiagramRemovalProof

/-- **Removal of the unipotent factor of a rational diagram.** Proof of
`DiagramRemovalStatement`. -/
theorem diagramRemoval : DiagramRemovalStatement.{u, v} :=
  DiagramRemovalProof.diagramRemoval_of diagramPowerLift

end Langlands.Endoscopy.Weighted

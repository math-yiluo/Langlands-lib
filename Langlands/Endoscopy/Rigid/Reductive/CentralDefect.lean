import Langlands.Endoscopy.Rigid.Reductive.TwistCoboundary
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # Cochains with a prescribed central defect -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

namespace Langlands.Endoscopy.Rigid.Reductive

open GroupScheme GroupScheme.GaloisPointComparison GroupScheme.TensorTorusPoints
open LocalDuality.NormalizerCocycleLift
open LocalDuality (torusAction)

universe u

set_option backward.isDefEq.respectTransparency false

private theorem locallyConstant_action {X Γ G : Type*} [TopologicalSpace X] [TopologicalSpace Γ]
    [Group G] {r : Γ → G ≃* G} {p : X → Γ} {m : X → G}
    (hr : ∀ x, IsLocallyConstant fun σ => r σ x) (hp : Continuous p) (hm : IsLocallyConstant m) :
    IsLocallyConstant fun x => r (p x) (m x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [((hr (m x)).comp_continuous hp).eventually_eq x, hm.eventually_eq x] with y h h'
  rw [h']
  exact h

section Correction

variable {Γ G A : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Group G] [AddCommGroup A] {j : A → G} {r : Γ → G ≃* G} {m : Γ → G}
  {act : Γ → A → A} {α : Γ × Γ → G}

/-- If a normalizer cochain acts on a torus through an action with vanishing
second cohomology, its defect can be changed to any given central two-cocycle
in the torus. -/
private theorem correct_defect (hj : ∀ a b, j (a + b) = j a * j b) (hinj : Function.Injective j)
    (hr : ∀ σ τ x, r (σ * τ) x = r σ (r τ x)) (hrc : ∀ x, IsLocallyConstant fun σ => r σ x)
    (hm : IsLocallyConstant m) (hact : ∀ σ a, m σ * r σ (j a) * (m σ)⁻¹ = j (act σ a))
    (hsub : ∀ σ a b, act σ (a - b) = act σ a - act σ b)
    (hneg : ∀ σ a, act σ (-a) = -act σ a)
    (hdef : ∀ σ τ, ∃ a, j a = m σ * r σ (m τ) * (m (σ * τ))⁻¹)
    (hsplit : ∀ c : Γ × Γ → A, IsLocallyConstant c →
      (∀ σ τ υ, c (σ * τ, υ) + c (σ, τ) = act σ (c (τ, υ)) + c (σ, τ * υ)) →
      ∃ f : Γ → A, IsLocallyConstant f ∧ ∀ σ τ, c (σ, τ) = act σ (f τ) - f (σ * τ) + f σ)
    (hα : IsLocallyConstant α) (hmem : ∀ p, ∃ a, j a = α p)
    (hcent : ∀ p x, Commute (α p) x)
    (hcoc : ∀ σ τ υ, α (σ * τ, υ) * α (σ, τ) = r σ (α (τ, υ)) * α (σ, τ * υ)) :
    ∃ n : Γ → G, IsLocallyConstant n ∧ ∀ σ τ, n σ * r σ (n τ) = α (σ, τ) * n (σ * τ) := by
  choose c hc using fun p : Γ × Γ => hdef p.1 p.2
  choose d hd using hmem
  have hd' : IsLocallyConstant d := by
    apply IsLocallyConstant.desc _ j _ hinj
    rwa [show j ∘ d = α from funext hd]
  have hc' : IsLocallyConstant c := by
    apply IsLocallyConstant.desc _ j _ hinj
    rw [show j ∘ c = fun p => m p.1 * r p.1 (m p.2) * (m (p.1 * p.2))⁻¹ from funext hc]
    exact ((hm.comp_continuous continuous_fst).mul
      (locallyConstant_action hrc continuous_fst (hm.comp_continuous continuous_snd))).mul
        (hm.comp_continuous continuous_mul).inv
  have hdc (σ τ υ : Γ) : d (σ * τ, υ) + d (σ, τ) = act σ (d (τ, υ)) + d (σ, τ * υ) := by
    have h := (hcent (τ, υ) ((r σ).symm (m σ))).map (r σ)
    rw [MulEquiv.apply_symm_apply] at h
    apply hinj
    rw [hj, hj, ← hact, hd, hd, hd, hd, h.symm.eq, mul_assoc (r σ _),
      mul_inv_cancel, mul_one, hcoc]
  have hcc (σ τ υ : Γ) : c (σ * τ, υ) + c (σ, τ) = act σ (c (τ, υ)) + c (σ, τ * υ) :=
    defect_cocycle hj hinj hr hact (fun a b => hc (a, b)) σ τ υ
  obtain ⟨f, hf, hδ⟩ := hsplit (fun p => c p - d p) (hc'.sub hd') (by
    intro σ τ υ
    rw [hsub, sub_add_sub_comm, hcc, hdc]
    abel)
  refine ⟨fun σ => j (-f σ) * m σ, (hf.neg.comp j).mul hm, fun σ τ => ?_⟩
  have he : d (σ, τ) + -f (σ * τ) = -f σ + act σ (-f τ) + c (σ, τ) := by
    have h := sub_eq_iff_eq_add.mp (hδ σ τ)
    rw [hneg, h]
    abel
  have hcστ : j (c (σ, τ)) = m σ * r σ (m τ) * (m (σ * τ))⁻¹ := hc (σ, τ)
  rw [← hd, ← mul_assoc (j (d _)), ← hj, he, hj, hj, ← hact, hcστ, map_mul]
  group

end Correction

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

set_option maxHeartbeats 1600000 in
/-- Lift a prescribed central defect by a cochain of normalizer representatives
corrected with tensor points of the torus. The geometric normalizer calculation
uses the construction in `LocalDuality.NormalizerCocycleLiftProof`. -/
theorem exists_cochain_of_twist
    (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsConnectedReductive H)
    (U : CommGroupScheme (Spec (CommRingCat.of F))) (i : U.toGrp ⟶ H) (hi : IsMaximalTorus i)
    [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X.hom]
    {I : Type u}
    (P : RootDatum I
      (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U))
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)))
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) P)
    (ρ : (K ≃ₐ[F] K) →* RootPairing.Aut P)
    (hρ : ∀ (σ : K ≃ₐ[F] K)
      (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)),
      (ρ σ).coweightEquiv ν = torusAction F K U σ⁻¹ ν)
    (w : (K ≃ₐ[F] K) → P.weylGroup) (hwc : IsLocallyConstant w)
    (hwm : ∀ σ τ : K ≃ₐ[F] K, (w (σ * τ) : RootPairing.Aut P) * ρ (σ * τ) =
      ((w σ : RootPairing.Aut P) * ρ σ) * ((w τ : RootPairing.Aut P) * ρ τ))
    (hsplit : SplitsTensor (twistRepresentation (fun σ => (w σ).val * ρ σ) hwm))
    (α : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → rationalPoints (baseChanged F K H))
    (hα : IsLocallyConstant α)
    (hcen : ∀ p, α p ∈ (center (baseChanged F K H)).carrier (Over.mk (𝟙 _)))
    (hcoc : ∀ σ τ υ, α (σ * τ, υ) * α (σ, τ) =
      rationalConjugate F K H σ (α (τ, υ)) * α (σ, τ * υ)) :
    ∃ n : (K ≃ₐ[F] K) → rationalPoints (baseChanged F K H), IsLocallyConstant n ∧
      ∀ σ τ, n σ * rationalConjugate F K H σ (n τ) = α (σ, τ) * n (σ * τ) := by
  /- Structural input: the base change of `i` is a split maximal torus whose centralizer is
  the torus itself. -/
  have : Smooth H.X.hom := hH.smooth
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have hHK : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj H) :=
    hH.baseChange_of_algebraicExtension
  have hiK : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) :=
    maximalTorusBaseChangeForward F K H U i hi
  have : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom.left :=
    hiK.2.1
  have : Mono ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom.left :=
    ((IsClosedImmersion.iff_isFinite_and_mono
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom.left).1 hiK.2.1).2
  have hT := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) U hi.1
  have hcent := maximalTorusCentralizer K _ hHK _ _ hiK
  /- Weyl lifts and the twisted action on cocharacters. -/
  choose nL θL hnL hθL using fun u : P.weylGroup =>
    hP.exists_isNormalizingPoint_comp_eq_coweightEquiv u.2
  let ψ := twistRepresentation.{u} (fun σ => (w σ).val * ρ σ) hwm
  have hψ : ∀ σ ν, ψ σ ν = ((w σ⁻¹ : RootPairing.Aut P) * ρ σ⁻¹).coweightEquiv ν :=
    fun _ _ => rfl
  obtain ⟨n', hn'eq⟩ : ∃ n' : (K ≃ₐ[F] K) → rationalPoints (baseChanged F K H),
      ∀ σ, n' σ = rationalConjugate F K H σ (nL (w σ⁻¹)) := ⟨_, fun _ => rfl⟩
  obtain ⟨θ', hθ'eq⟩ : ∃ θ' : (K ≃ₐ[F] K) →
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U ≅
        (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U),
      ∀ σ, θ' σ = torusAutGaloisTransport F K σ (θL (w σ⁻¹)) := ⟨_, fun _ => rfl⟩
  have hn' : ∀ σ, IsNormalizingPoint (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) (n' σ) (θ' σ) := by
    intro σ
    rw [hn'eq, hθ'eq]
    exact (hnL (w σ⁻¹)).rationalConjugate F K i σ
  have hθ' : ∀ σ ν, torusAction F K U σ ν ≫ (θ' σ).hom = ψ σ ν := by
    intro σ ν
    rw [hθ'eq, torusAction_comp_torusAutGaloisTransport, hθL, hψ, coweightEquiv_mul_apply, hρ,
      inv_inv]
  /- Tensor points and the defect of `n'`. -/
  have hj : ∀ a b, torusPoint F K i (a + b) = torusPoint F K i a * torusPoint F K i b :=
    torusPoint_add i
  have hinj : Function.Injective (torusPoint F K i) := torusPoint_injective i hT
  have hr : ∀ σ τ x, rationalConjugate F K H (σ * τ) x =
      rationalConjugate F K H σ (rationalConjugate F K H τ x) :=
    fun σ τ x => rationalConjugate_mul F K H σ τ x
  have hact : ∀ σ a, n' σ * rationalConjugate F K H σ (torusPoint F K i a) * (n' σ)⁻¹ =
      torusPoint F K i (tensorAction ψ σ a) :=
    fun σ a => conj_rationalConjugate_torusPoint i (hn' σ) σ (ψ σ) (hθ' σ) a
  have hdef : ∀ σ τ, ∃ a, torusPoint F K i a =
      n' σ * rationalConjugate F K H σ (n' τ) * (n' (σ * τ))⁻¹ := by
    intro σ τ
    have hm := ((hn' σ).mul ((hn' τ).rationalConjugate F K i σ)).mul (hn' (σ * τ)).inv
    have hθd : (θ' (σ * τ)).symm ≪≫ (torusAutGaloisTransport F K σ (θ' τ) ≪≫ θ' σ) =
        Iso.refl _ := by
      apply eq_refl_of_comp_hom_eq hP.1 hT
      have key : ∀ l, torusAction F K U (σ * τ) l ≫
          (torusAutGaloisTransport F K σ (θ' τ)).hom ≫ (θ' σ).hom =
            torusAction F K U (σ * τ) l ≫ (θ' (σ * τ)).hom := by
        intro l
        have e2 : torusAction F K U (σ * τ) l = torusAction F K U σ (torusAction F K U τ l) :=
          LinearMap.congr_fun (map_mul (torusAction F K U) σ τ) l
        rw [hθ' (σ * τ), e2, ← Category.assoc, torusAction_comp_torusAutGaloisTransport, hθ',
          hθ']
        exact (LinearMap.congr_fun (map_mul ψ σ τ) l).symm
      intro ν
      have key' := key (torusAction F K U (σ * τ)⁻¹ (ν ≫ (θ' (σ * τ)).inv))
      rw [Representation.self_inv_apply] at key'
      rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc ν, key', Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [hθd] at hm
    have hm' : n' σ * rationalConjugate F K H σ (n' τ) * (n' (σ * τ))⁻¹ ∈
        centralizerPoints (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
          ((GroupScheme.baseChange (algebraBaseMap F K)).map i) := hm
    have hmem := centralizerPoints_le_torusCentralizer
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) hm'
    rw [hcent] at hmem
    exact exists_torusPoint_eq i hT hmem
  have hrc (x) : IsLocallyConstant fun σ => rationalConjugate F K H σ x := by
    apply IsLocallyConstant.desc _ (baseChangeCoeffEquiv F K H) _
      (baseChangeCoeffEquiv F K H).injective
    simp only [Function.comp_def, baseChangeCoeffEquiv_rationalConjugate]
    exact AnisotropicTorusH2.isLocallyConstant_smul F K hH (baseChangeCoeffEquiv F K H x)
  have hnloc : IsLocallyConstant n' := by
    rw [funext hn'eq]
    exact locallyConstant_action hrc continuous_id ((hwc.comp_continuous continuous_inv).comp nL)
  refine correct_defect hj hinj hr hrc hnloc hact (fun σ => map_sub (tensorAction ψ σ))
    (fun σ => map_neg (tensorAction ψ σ)) hdef hsplit hα ?_ ?_ hcoc
  · intro p
    have hmem := center_le_torusCentralizer
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) _ (hcen p)
    rw [hcent] at hmem
    exact exists_torusPoint_eq i hT hmem
  · exact fun p x => commute_of_mem_center (hcen p) x

end Langlands.Endoscopy.Rigid.Reductive

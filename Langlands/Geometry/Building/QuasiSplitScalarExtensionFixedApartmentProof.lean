import Langlands.Geometry.Building.QuasiSplitScalarExtensionFixedApartmentStatement
import Langlands.Geometry.Building.QuasiSplitChevalleyGalois
import Langlands.Geometry.Building.Admissible.ApartmentEmbedding.RootAnnihilator
import Langlands.Geometry.Building.GenericApartmentInjection
import Langlands.Geometry.Building.QuasiSplitApartmentShifts
import Langlands.Geometry.Building.UnramifiedValuationDescentReduction
import Langlands.GroupScheme.SimplyConnected.DerivedCoverSplitTorusAssembly

/-! # The fixed apartment under finite Galois scalar extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace
open scoped CategoryTheory.MonObj

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private theorem linearAverage_eval_eq {Γ W : Type u} [Group Γ] [Fintype Γ]
    [AddCommGroup W] [Module ℝ W] (ρ : Γ →* (W ≃ₗ[ℝ] W)) (p : W →ₗ[ℝ] ℝ)
    (w : W) (h : ∀ σ : Γ, p (ρ σ w) = p w) : p (linearAverage ρ w) = p w := by
  have hmem : linearAverage ρ w - w ∈ p.ker :=
    linearAverage_sub_mem ρ p.ker w (fun σ => by
      rw [LinearMap.mem_ker, map_sub, h σ, sub_self])
  exact sub_eq_zero.mp (by simpa only [LinearMap.mem_ker, map_sub] using hmem)

/-- KP §7.9.2 for the quasi-split apartment and the actual scalar-extension map. -/
theorem quasiSplitScalarExtensionFixedApartment :
    QuasiSplitScalarExtensionFixedApartmentStatement.{u} := by
  intro k ℓ _ _ _ _ _ G _ _ _ v hv hH B K _ _ _ _ _ _ _ _ P hj hjc C a ha hCa y
  classical
  let : Fintype (ℓ ≃ₐ[k] ℓ) := Fintype.ofFinite _
  let : Fintype (K ≃ₐ[ℓ] K) := Fintype.ofFinite _
  let b₀ := algebraBaseMap k ℓ
  let Tℓ := (CommGroupScheme.baseChange b₀).obj P.torus
  let Gℓ := baseChanged k ℓ G
  let : IsAffineHom Tℓ.X.hom := (baseChangeTower_isClosedSubgroup (ℓ := ℓ) P hjc).isAffineHom
  let : IsAffineHom P.torus.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.X.hom := hjc.locallyOfFiniteType
  have : IsAffine P.torus.X.left := isAffine_of_isAffineHom P.torus.X.hom
  let s : B.S ⟶ P.torus := Additive.ofMul (torusCentralizerFactor B.i hj)
  let A : C.S ⟶ Tℓ := Additive.ofMul a
  have hs : CommGroupScheme.groupHom s ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hj
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hsLargest : IsLargestSplitSubtorus (CommGroupScheme.groupHom s) :=
    ((hs.symm ▸ B.isMaximalSplitTorus : IsMaximalSplitTorus
      (CommGroupScheme.groupHom s ≫ P.inclusion)).of_comp hjc).isLargestSplitSubtorus
  obtain ⟨s₁, hs₁, _⟩ := ha.2 ((CommGroupScheme.baseChange b₀).obj B.S)
    ((GroupScheme.baseChange b₀).map (CommGroupScheme.groupHom s)) (hS.baseChange b₀)
  let s₀ : (CommGroupScheme.baseChange b₀).obj B.S ⟶ C.S := Additive.ofMul s₁
  have hs₀ : CommGroupScheme.groupHom s₀ ≫ C.i = (GroupScheme.baseChange b₀).map B.i := by
    change s₁ ≫ C.i = _
    rw [← hCa, ← Category.assoc, hs₁, ← Functor.map_comp, hs]
  have hsComp : s₀ ≫ A = (CommGroupScheme.baseChange b₀).map s :=
    congrArg Additive.ofMul hs₁
  let d : V B.S →ₗ[ℝ] V C.S :=
    (cocharacterMapReal s₀).comp (splitCocharacterBaseChange (K := ℓ) B.S hS).toLinearMap
  have hd (z : V B.S) : cocharacterMapReal A (d z) = descentCocharacterMap k ℓ s hS z := by
    change cocharacterMapReal A (cocharacterMapReal s₀
      (splitCocharacterBaseChange (K := ℓ) B.S hS z)) = _
    rw [← LinearMap.comp_apply, ← cocharacterMapReal_comp, hsComp]
    rfl
  let hJ := baseChangeTower_represents hv hH P B hj C a ha hCa
  let hJc := baseChangeTower_isClosedSubgroup (ℓ := ℓ) P hjc
  let x₀ := B.chevalleyPoint hv hH P hj hjc
  let o := C.chevalleyPoint (henselianExtensionValuation_surjective hv hH ℓ)
    (henselianExtensionValuation_henselian hv hH ℓ) (P.baseChangeTower ℓ) hJ hJc
  let θ := quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa
  let e : ℝ := henselianRamificationIndex hv hH ℓ
  have he : e ≠ 0 := by
    have hpos : 0 < (henselianRamificationIndex hv hH ℓ : ℝ) := by
      exact_mod_cast (henselianRamificationIndex_spec hv hH ℓ).1
    exact hpos.ne'
  have hmove (z : V B.S) :
      θ.embedding (B.apartmentMap ((rootAnnihilator B.i).mkQ z +ᵥ x₀)) =
        C.apartmentMap ((rootAnnihilator C.i).mkQ (e • d z) +ᵥ o) :=
    quasiSplitFiniteSeparableExtension_apartmentMap_vadd hv hH P B hj hjc C a ha hCa s₀ hs₀ z
  let ρ := galoisCocharacterAction k ℓ P.torus
  let χ := characterLattice.galoisRepresentation k ℓ P.torus
  have horigin (σ : ℓ ≃ₐ[k] ℓ) (c : characterLattice Tℓ) (n : ℕ)
      (b b' : characterLattice C.S) (hn : 0 < n)
      (hb : A ≫ c = n • b) (hb' : A ≫ χ σ c = n • b')
      (g : rationalPoints Gℓ) : o.val b' (rationalConjugate k ℓ G σ g) = o.val b g := by
    obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := ℓ) K σ
    change τ.restrictNormal ℓ = σ at hτ
    subst σ
    exact chevalleyPoint_baseChangeTower_conjugate_value hv hH P C a ha hCa hJ hJc τ hn hb hb' g
  change (∃ x : B.Apartment, θ.embedding (B.apartmentMap x) = C.apartmentMap y) ↔ _
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := KPApartmentData.exists_mk_vadd_eq x₀ x
    have hy := C.apartment.apartmentMap_injective C.isConnectedReductive C.isMaximalSplitTorus
      ((hmove z).symm.trans hx)
    subst y
    intro σ c n b b' hn hb hb' g
    change A ≫ c = n • b at hb
    change A ≫ χ σ c = n • b' at hb'
    let w := e • d z
    have hpush : cocharacterMapReal A w = descentCocharacterMap k ℓ s hS (e • z) := by
      simp only [w, map_smul, hd]
    have hfixed : ρ σ (cocharacterMapReal A w) = cocharacterMapReal A w := by
      rw [hpush]
      exact galoisCocharacterAction_descentCocharacterMap s hS σ (e • z)
    have heval := eval_galoisCocharacterAction k ℓ P.torus σ c (cocharacterMapReal A w)
    change eval Tℓ (χ σ c) (ρ σ (cocharacterMapReal A w)) = _ at heval
    rw [hfixed, eval_cocharacterMapReal, hb', eval_cocharacterMapReal, hb,
      eval_nsmul_char, eval_nsmul_char] at heval
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hshift : eval C.S b' w = eval C.S b w := mul_left_cancel₀ hn' heval
    change ((Submodule.Quotient.mk w : TranslationSpace C.i) +ᵥ o).val b'
      (rationalConjugate k ℓ G σ g) = ((Submodule.Quotient.mk w : TranslationSpace C.i) +ᵥ o).val b g
    rw [KPApartmentData.val_mk_vadd_apply, KPApartmentData.val_mk_vadd_apply,
      horigin σ c n b b' hn hb hb' g, hshift]
  · intro hfix
    obtain ⟨w, rfl⟩ := KPApartmentData.exists_mk_vadd_eq o y
    let W := cocharacterMapReal A w
    obtain ⟨z, hz⟩ := exists_descentCocharacterMap_eq k ℓ s hS hsLargest (linearAverage ρ W)
      (linearAverage_fixed ρ W)
    have hdiff : w - d z ∈ rootAnnihilator C.i := by
      rw [mem_rootAnnihilator]
      intro b hb
      obtain ⟨g, -, hfin⟩ := o.isValuation.exists_ne_top hb
      obtain ⟨c, n, hn, hc, htest⟩ := SplitPartCharacter.exists_galois_restriction_multiple
        A ha P.isSplitTorus_baseChange b
      have hconst (σ : ℓ ≃ₐ[k] ℓ) : eval Tℓ c (ρ σ W) = eval Tℓ c W := by
        obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := ℓ) K σ⁻¹
        change τ.restrictNormal ℓ = σ⁻¹ at hτ
        obtain ⟨b', hc'⟩ := htest τ
        change A ≫ χ (τ.restrictNormal ℓ) c = n • b' at hc'
        rw [hτ] at hc'
        have hval := hfix σ⁻¹ c n b b' hn hc hc' g
        rw [KPApartmentData.val_mk_vadd_apply, KPApartmentData.val_mk_vadd_apply,
          horigin σ⁻¹ c n b b' hn hc hc' g] at hval
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin
        simp only [← hr, ← WithTop.coe_add, WithTop.coe_inj] at hval
        have hshift : eval C.S b' w = eval C.S b w := add_left_cancel hval
        change eval Tℓ c (galoisCocharacterAction k ℓ P.torus σ W) = eval Tℓ c W
        rw [eval_galoisCocharacterAction_right]
        change eval Tℓ (χ σ⁻¹ c) (cocharacterMapReal A w) = eval Tℓ c (cocharacterMapReal A w)
        rw [eval_cocharacterMapReal, hc', eval_cocharacterMapReal, hc,
          eval_nsmul_char, eval_nsmul_char, hshift]
      have havg := linearAverage_eval_eq ρ (eval Tℓ c) W hconst
      rw [← hz, ← hd] at havg
      change eval Tℓ c (cocharacterMapReal A (d z)) = eval Tℓ c (cocharacterMapReal A w) at havg
      rw [eval_cocharacterMapReal, eval_cocharacterMapReal, hc,
        eval_nsmul_char, eval_nsmul_char] at havg
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [map_sub, (mul_left_cancel₀ hn' havg), sub_self]
    have hq : (rootAnnihilator C.i).mkQ w = (rootAnnihilator C.i).mkQ (d z) :=
      (Submodule.Quotient.eq _).mpr hdiff
    have hscale : e • d (e⁻¹ • z) = d z := by
      rw [map_smul, smul_smul, mul_inv_cancel₀ he, one_smul]
    refine ⟨(rootAnnihilator B.i).mkQ (e⁻¹ • z) +ᵥ x₀, (hmove (e⁻¹ • z)).trans ?_⟩
    rw [hscale, ← hq, Submodule.mkQ_apply]

end Langlands.Geometry.Building

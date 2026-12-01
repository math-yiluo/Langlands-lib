import Langlands.AlgebraicGeometry.Modules.PowerContractionLocus
import Langlands.AlgebraicGeometry.Modules.TensorLocalUnitFactorizationProof
import Langlands.AlgebraicGeometry.Picard.InverseLineBundleEulerPolynomial
import Langlands.AlgebraicGeometry.Picard.OpenImmersionIdealLocalFreeness
import Langlands.AlgebraicGeometry.Picard.PositiveTensorPowerAmpleProof
import Langlands.AlgebraicGeometry.Picard.ProperAmpleClosedImmersionBySectionsProof
import Langlands.AlgebraicGeometry.Picard.TensorRankOneProof

/-!
# Sections of a line bundle as maps from an inverse to the structure sheaf

Let `M` and `Q` be module sheaves on a scheme `X` with a pairing `ε : M ⊗ Q ⟶ 𝒪_X`. A global
section `t` of `M` gives the map `pairingContraction ε t : Q ⟶ 𝒪_X`, `q ↦ ε(t ⊗ q)`. When `ε`
is an isomorphism, `Q = Pⁿ` is a tensor power of a module sheaf `P`, and both `P` and `M` have
frames around every point, the nonvanishing locus of this map (module
`PowerContractionLocus`) is the trivialization open of `t`
(`nonvanishing_pairingContraction`). The frame hypotheses are needed: for `P = 0`, `n = 0`,
`M = 𝒪_X` with the unit pairing and `t = 1` on a nonempty scheme, the nonvanishing locus, a
union over frames of `P`, is empty while the trivialization open of `t` is `X`. For a line bundle `L` with inverse `P`, this
identifies sections of `Lⁿ` with maps `Pⁿ ⟶ 𝒪_X` together with their loci `X_t`.

As an application, let `X` be integral and not affine, with every nonzero global function a
unit, and let `L` be ample. A module sheaf `Q` with frames around every point and
`L ⊗ Q ≅ 𝒪_X` has no nonzero global sections (`globalSections_eq_zero_of_isAmple`), and every
positive tensor power of the inverse of `L` has no nonzero global sections
(`inverse_tensorPow_globalSections_eq_zero`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.Modules.BiCech Langlands.AlgebraicGeometry.Modules.PowerContraction
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard.InverseSectionContraction

variable {X : Scheme.{u}}

/-- The left unitor sends the pure tensor `a ⊗ m` to `a • m`. -/
lemma tensorLeftUnitor_pureSection (M : X.Modules) (W : X.Opens) (a : Γ(X, W))
    (m : Γ(M, W)) :
    (tensorLeftUnitor M).hom.app W (pureSection (structureSheaf X) M W a m) = a • m := by
  have h := congrArg (fun k => k.app (op W) (a ⊗ₜ[Γ(X, W)] m))
    (tensorSheafifyUnit_comp_tensorHomEquiv_symm (structureSheaf X) M M (MonoidalCategory.leftUnitor M.val).hom)
  rw [← tensorLeftUnitor_hom_eq] at h
  exact h

lemma tensorLeftUnitor_inv_app (M : X.Modules) (W : X.Opens) (m : Γ(M, W)) :
    (tensorLeftUnitor M).inv.app W m = pureSection (structureSheaf X) M W (1 : Γ(X, W)) m := by
  have h := tensorLeftUnitor_pureSection M W 1 m
  rw [one_smul] at h
  calc (tensorLeftUnitor M).inv.app W m
      = (tensorLeftUnitor M).inv.app W ((tensorLeftUnitor M).hom.app W
          (pureSection (structureSheaf X) M W (1 : Γ(X, W)) m)) := by rw [h]
    _ = _ := by
      change ((tensorLeftUnitor M).hom.app W ≫ (tensorLeftUnitor M).inv.app W) _ = _
      rw [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id, Scheme.Modules.Hom.id_app]
      rfl

/-- Contraction with a global section `t` of `M` through a pairing `ε : M ⊗ Q ⟶ 𝒪_X`:
the map `Q ⟶ 𝒪_X`, `q ↦ ε(t ⊗ q)`. -/
def pairingContraction {M Q : X.Modules} (ε : tensorObj M Q ⟶ structureSheaf X)
    (t : GlobalSections M) : Q ⟶ structureSheaf X :=
  (tensorLeftUnitor Q).inv ≫ tensorMap (sectionHom M t) (𝟙 Q) ≫ ε

lemma pairingContraction_app {M Q : X.Modules} (ε : tensorObj M Q ⟶ structureSheaf X)
    (t : GlobalSections M) (W : X.Opens) (q : Γ(Q, W)) :
    (pairingContraction ε t).app W q =
      ε.app W (pureSection M Q W (M.presheaf.map (homOfLE le_top).op t) q) := by
  change ε.app W ((tensorMap (sectionHom M t) (𝟙 Q)).app W
    ((tensorLeftUnitor Q).inv.app W q)) = _
  rw [tensorLeftUnitor_inv_app, tensorMap_pureSection, sectionHom_app_one,
    Scheme.Modules.Hom.id_app]
  rfl

/-- A frame of the structure sheaf is a unit. -/
lemma isUnit_of_isFrameOn {W : X.Opens} {u : Γ(structureSheaf X, W)}
    (hu : Scheme.Modules.IsFrameOn u W) : IsUnit (show Γ(X, W) from u) := by
  obtain ⟨c, hc⟩ := (isFrameOn_bijective hu).2 (show Γ(structureSheaf X, W) from (1 : Γ(X, W)))
  exact IsUnit.of_mul_eq_one_right c hc

/-- The pairing of two frames under an isomorphism `M ⊗ Q ≅ 𝒪_X` is a unit. -/
lemma isUnit_pairing {M Q : X.Modules} (ε : tensorObj M Q ≅ structureSheaf X) {W : X.Opens}
    {f : Γ(M, W)} {q : Γ(Q, W)} (hf : Scheme.Modules.IsFrameOn f W)
    (hq : Scheme.Modules.IsFrameOn q W) :
    IsUnit (show Γ(X, W) from ε.hom.app W (pureSection M Q W f q)) :=
  isUnit_of_isFrameOn ((isFrameOn_tsec hf hq).map_iso ε)

/-- A unit multiple of a frame is a frame. -/
lemma isFrameOn_unit_smul {M : X.Modules} {W : X.Opens} {f : Γ(M, W)}
    (hf : Scheme.Modules.IsFrameOn f W) {u : Γ(X, W)} (hu : IsUnit u) :
    Scheme.Modules.IsFrameOn (u • f) W := by
  intro W' hW' _
  have e : M.presheaf.map (homOfLE hW').op (u • f) =
      X.presheaf.map (homOfLE hW').op u • M.presheaf.map (homOfLE hW').op f :=
    M.map_smul _ _ _
  rw [e]
  have hu' : IsUnit (X.presheaf.map (homOfLE hW').op u) := hu.map _
  have hb := isFrameOn_bijective (isFrameOn_res hf hW')
  have : (fun g : Γ(X, W') => g • (X.presheaf.map (homOfLE hW').op u •
      M.presheaf.map (homOfLE hW').op f)) =
      (fun g : Γ(X, W') => g • M.presheaf.map (homOfLE hW').op f) ∘
        (fun g => g * X.presheaf.map (homOfLE hW').op u) := by
    funext g
    simp only [Function.comp_apply, smul_smul]
  rw [this]
  exact hb.comp (hu'.unit.mulRight_bijective)

/-- Membership in the trivialization open of a global section `t`, read off from the
coefficient of `t` on a frame. -/
lemma mem_trivializationOpen_iff_isUnit {M : X.Modules} (t : GlobalSections M) {V : X.Opens}
    {f : Γ(M, V)} (hf : Scheme.Modules.IsFrameOn f V) {c : Γ(X, V)}
    (hc : c • f = M.presheaf.map (homOfLE le_top).op t) {x : X} (hx : x ∈ V) :
    x ∈ trivializationOpen M t ↔ IsUnit (X.presheaf.germ V x hx c) := by
  constructor
  · intro ht
    let U := trivializationOpen M t ⊓ V
    have hU : U ≤ V := inf_le_right
    have hxU : x ∈ U := ⟨ht, hx⟩
    have hb := ProperAmpleClosedImmersionBySections.frame_of_trivializesOn M t
      (trivializesOn_trivializationOpen M t) U inf_le_left
    obtain ⟨a, ha⟩ := hb.2 (M.presheaf.map (homOfLE hU).op f)
    simp only at ha
    have hres : M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t =
        X.presheaf.map (homOfLE hU).op c • M.presheaf.map (homOfLE hU).op f := by
      rw [← res_res M (le_top : V ≤ ⊤) hU, ← hc]
      exact M.map_smul _ _ _
    rw [hres, smul_smul] at ha
    have h1 : a * X.presheaf.map (homOfLE hU).op c = 1 := by
      apply (isFrameOn_bijective (isFrameOn_res hf hU)).1
      simp only
      rw [ha, one_smul]
    have hunit : IsUnit (X.presheaf.map (homOfLE hU).op c) := IsUnit.of_mul_eq_one_right a h1
    rw [← X.presheaf.germ_res_apply (homOfLE hU) x hxU c]
    exact hunit.map _
  · intro hu
    rw [← Scheme.mem_basicOpen X c x hx] at hu
    let D := X.basicOpen c
    have hD : D ≤ V := X.basicOpen_le c
    have hunit : IsUnit (X.presheaf.map (homOfLE hD).op c) :=
      X.toRingedSpace.isUnit_res_basicOpen c
    have hframe := isFrameOn_unit_smul (isFrameOn_res hf hD) hunit
    have hres : X.presheaf.map (homOfLE hD).op c • M.presheaf.map (homOfLE hD).op f =
        M.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op t := by
      rw [← res_res M (le_top : V ≤ ⊤) hD, ← hc]
      exact (M.map_smul _ _ _).symm
    rw [hres] at hframe
    refine ProperAmpleClosedImmersionBySections.le_trivializationOpen_of_frame M t D
      (fun W hW => ?_) hu
    have h := hframe hW hW
    rwa [res_res] at h

/-- **Nonvanishing locus of a pairing contraction.** If `P` and `M` have frames around
every point and `ε : M ⊗ Pⁿ ≅ 𝒪_X`, the nonvanishing locus of `q ↦ ε(t ⊗ q)` is the
trivialization open of `t`. -/
theorem nonvanishing_pairingContraction {P M : X.Modules}
    (hP : ∀ x : X, ∃ (W : X.Opens) (e : Γ(P, W)), x ∈ W ∧ Scheme.Modules.IsFrameOn e W)
    (hM : ∀ x : X, ∃ (W : X.Opens) (e : Γ(M, W)), x ∈ W ∧ Scheme.Modules.IsFrameOn e W)
    {n : ℕ} (ε : tensorObj M (tensorPow P n) ≅ structureSheaf X) (t : GlobalSections M) :
    nonvanishing (pairingContraction ε.hom t) = trivializationOpen M t := by
  refine SetLike.ext fun x => ?_
  obtain ⟨W, e, hxW, he⟩ := hP x
  obtain ⟨V, f, hxV, hf⟩ := hM x
  have hxU : x ∈ W ⊓ V := ⟨hxW, hxV⟩
  have he' := isFrameOn_res he (inf_le_left : W ⊓ V ≤ W)
  have hf' := isFrameOn_res hf (inf_le_right : W ⊓ V ≤ V)
  obtain ⟨c, hc⟩ := (isFrameOn_bijective hf').2
    (M.presheaf.map (homOfLE (le_top : W ⊓ V ≤ ⊤)).op t)
  simp only at hc
  rw [mem_nonvanishing_iff _ he' hxU, mem_trivializationOpen_iff_isUnit t hf' hc hxU, coeff,
    pairingContraction_app, ← hc, pureSection, tsec_smul, Scheme.Modules.Hom.app_smul]
  change IsUnit (X.presheaf.germ (W ⊓ V) x hxU (c * _)) ↔ _
  rw [map_mul]
  exact IsUnit.mul_iff.trans (and_iff_left
    ((isUnit_pairing ε hf' (isFrameOn_powSection he' n)).map _))

/-- **No global sections of the inverse of an ample line bundle.** Let `X` be integral,
not affine, with every nonzero global function a unit, let `L` be ample and `Q` a module
sheaf with frames around every point and `L ⊗ Q ≅ 𝒪_X`. Then `Γ(X, Q) = 0`. -/
theorem globalSections_eq_zero_of_isAmple [IsIntegral X] (L : LineBundle X) (hL : L.IsAmple)
    {Q : X.Modules}
    (hQ : ∀ x : X, ∃ (W : X.Opens) (e : Γ(Q, W)), x ∈ W ∧ Scheme.Modules.IsFrameOn e W)
    (eQ : tensorObj L.obj Q ≅ structureSheaf X)
    (hΓ : ∀ φ : Γ(X, ⊤), φ ≠ 0 → IsUnit φ) (hX : ¬ IsAffineOpen (⊤ : X.Opens))
    (t : Γ(Q, ⊤)) : t = 0 := by
  by_contra ht
  -- a frame on which `t` has a nonzero coefficient
  have hex : ∃ (x : X) (W : X.Opens) (e : Γ(Q, W)) (hx : x ∈ W) (c : Γ(X, W)),
      Scheme.Modules.IsFrameOn e W ∧ c • e = Q.presheaf.map (homOfLE le_top).op t ∧
        c ≠ 0 := by
    by_contra hno
    push Not at hno
    apply ht
    refine eq_of_locally_eq Q t 0 fun x _ => ?_
    obtain ⟨W, e, hxW, he⟩ := hQ x
    obtain ⟨c, hc⟩ := (isFrameOn_bijective he).2 (Q.presheaf.map (homOfLE le_top).op t)
    simp only at hc
    have h0 := hno x W e hxW c he hc
    refine ⟨W, le_top, hxW, ?_⟩
    rw [← hc, h0, zero_smul, map_zero]
  obtain ⟨x, W, e, hxW, c, he, hc, hc0⟩ := hex
  obtain ⟨n, -, s, hxs, hs⟩ := hL.exists_section x
  have hM : ∀ y : X, ∃ (V : X.Opens) (f : Γ(tensorPow L.obj n, V)), y ∈ V ∧
      Scheme.Modules.IsFrameOn f V := by
    intro y
    obtain ⟨V, hyV, f, hf⟩ := OpenImmersionIdeal.exists_isFrameOn_of_isLocallyFreeRankOne
      (tensorPow_isLocallyFreeRankOne X L n) y
    exact ⟨V, f, hyV, hf⟩
  let g := pairingContraction (tensorPowInverseIso L.obj Q eQ n).hom s
  have hnv : nonvanishing g = L.sectionOpen s :=
    nonvanishing_pairingContraction hQ hM (tensorPowInverseIso L.obj Q eQ n) s
  -- the global function `φ = g(tⁿ)`
  have hφ : ∀ {W : X.Opens} {e : Γ(Q, W)} {c : Γ(X, W)},
      c • e = Q.presheaf.map (homOfLE le_top).op t →
        X.presheaf.map (homOfLE le_top).op (coeff g t) = c ^ n * coeff g e := by
    intro W e c hc
    rw [← coeff_res, ← hc, coeff_smul]
  have hφ0 : coeff g t ≠ 0 := by
    intro h0
    have h1 := hφ hc
    rw [h0, map_zero] at h1
    have h2 := congrArg (fun a => X.presheaf.germ W x hxW a) h1
    simp only [map_zero, map_mul, map_pow] at h2
    have hu : IsUnit (X.presheaf.germ W x hxW (coeff g e)) := by
      rw [← mem_nonvanishing_iff g he hxW, hnv]
      exact hxs
    have hc' : X.presheaf.germ W x hxW c ≠ 0 := by
      intro h
      apply hc0
      apply germ_injective_of_isIntegral X x hxW
      rw [h, map_zero]
    exact mul_ne_zero (pow_ne_zero n hc') hu.ne_zero h2.symm
  have hφu := hΓ _ hφ0
  have htop : L.sectionOpen s = ⊤ := by
    rw [← hnv]
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨W', e', hzW', he'⟩ := hQ z
    obtain ⟨c', hc'⟩ := (isFrameOn_bijective he').2 (Q.presheaf.map (homOfLE le_top).op t)
    simp only at hc'
    have hu : IsUnit (c' ^ n * coeff g e') := by
      rw [← hφ hc']
      exact hφu.map _
    rw [mem_nonvanishing_iff g he' hzW']
    exact (isUnit_of_mul_isUnit_right hu).map _
  exact hX (htop ▸ hs)

/-- Frames of the tensor powers of a line bundle. -/
lemma exists_isFrameOn_tensorPow (L : LineBundle X) (n : ℕ) (x : X) :
    ∃ (W : X.Opens) (e : Γ(tensorPow L.obj n, W)), x ∈ W ∧ Scheme.Modules.IsFrameOn e W := by
  obtain ⟨V, hxV, f, hf⟩ := OpenImmersionIdeal.exists_isFrameOn_of_isLocallyFreeRankOne
    (tensorPow_isLocallyFreeRankOne X L n) x
  exact ⟨V, f, hxV, hf⟩

/-- **No global sections of positive powers of the inverse of an ample line bundle**, on an
integral nonaffine scheme whose nonzero global functions are units. -/
theorem inverse_tensorPow_globalSections_eq_zero [IsIntegral X] (L : LineBundle X)
    (hL : L.IsAmple) (hΓ : ∀ φ : Γ(X, ⊤), φ ≠ 0 → IsUnit φ)
    (hX : ¬ IsAffineOpen (⊤ : X.Opens)) {k : ℕ} (hk : 0 < k)
    (t : Γ(tensorPow L.inverse.obj k, ⊤)) : t = 0 := by
  let Lk : LineBundle X := ⟨tensorPow L.obj k, tensorPow_isLocallyFreeRankOne X L k⟩
  have hLk : Lk.IsAmple := positiveTensorPowerAmple X L Lk k hk hL ⟨Iso.refl _⟩
  have hQ : ∀ x : X, ∃ (W : X.Opens) (e : Γ(tensorPow L.inverse.obj k, W)), x ∈ W ∧
      Scheme.Modules.IsFrameOn e W := by
    intro x
    obtain ⟨W, hxW, e, he⟩ := OpenImmersionIdeal.exists_isFrameOn_of_isLocallyFreeRankOne
      L.inverse.property x
    exact ⟨W, powSection e k, hxW, isFrameOn_powSection he k⟩
  exact globalSections_eq_zero_of_isAmple Lk hLk hQ
    (tensorPowInverseIso L.obj L.inverse.obj L.tensorInverseIso k) hΓ hX t

end Langlands.AlgebraicGeometry.Picard.InverseSectionContraction

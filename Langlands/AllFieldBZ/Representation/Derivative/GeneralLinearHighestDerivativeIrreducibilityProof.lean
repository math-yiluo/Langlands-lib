import Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearHighestDerivativeIrreducibilityStatement
import Langlands.AllFieldBZ.Representation.Derivative.HighestDerivativeChainSegmentProduct
import Langlands.AllFieldBZ.Representation.Classification.MultisegmentSocleExhaustionProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalEmbeddingProof
import Langlands.AllFieldBZ.Representation.Category.Contragredient
import Langlands.Representation.Category.FiniteLengthHelpers
import Langlands.Representation.Classification.MirabolicDerivativeContragredient
import Langlands.Representation.Smooth.Admissibility.FiniteLengthReduction
import Langlands.Representation.Smooth.Contragredient.ExactProof
import Langlands.Representation.Twist.SubquotientProof

/-!
# Irreducibility of the highest general-linear derivative over local fields

The first assertion of Zelevinsky 1980, Theorem 8.1, over every nonarchimedean local
field. Realize `π` inside a precedence-ordered product `d` of segment socles and
`π' = |det| π̃` inside such a product `c`. The invariant pairings of `π` with `π̃` and of
`π'` with `|det|⁻¹ π` carry derivative chains into `π'` and `π`, which forces `c` and `d`
to have the same level sequence. The highest derivatives of `π` and `π'` are smooth dual to
one another, by applying the highest-derivative pairing theorem in both directions. A
proper nonzero quotient of the highest derivative of `π` would both lose and retain the
same iterated derivative chain: it loses it by exactness on the truncated product for `d`
and retains it by pairing with its smooth dual inside the truncated product for `c`.
See the paired Markdown.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open scoped NNReal

namespace Langlands.AllFieldBZ.Derivative

open Langlands.GeneralLinear Langlands.HarmonicAnalysis LocalFieldPackage.TopologicalData
open Langlands.AllFieldBZ.Classification
open Langlands.AllFieldBZ.Classification.MirabolicDerivativeContragredient
open Langlands.AllFieldBZ.Derivative.HighestDerivativeChain
open Langlands.AllFieldBZ.Derivative.CharacterTwist
open Langlands.Classification.MirabolicDerivativeContragredient (pairingContragredientHom)
open Langlands.Derivative.LevelCalculus (IsShortExact map_injective_of_exact iso_hom_injective)

universe uF uV uG

section SmoothDuality

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem eq_zero_of_forall_smoothDual (hG : CompactOpenCofinal G)
    (X : SmoothRep.{0, uG, uV} ℂ G) (x : X) (hx : ∀ ℓ : X.contragredient, ℓ.val x = 0) :
    x = 0 := by
  apply smoothBidual_injective_of_compact_cofinal hG X.representation X.isSmooth
  rw [map_zero]
  exact Subtype.ext (LinearMap.ext hx)

private theorem pairingHom_injective {X Y : SmoothRep.{0, uG, uV} ℂ G}
    (γ : InvariantBilinear.forms X.representation Y.representation (fun _ => (1 : ℂ)))
    (hγ : ∀ y : Y, (∀ x : X, γ.val x y = 0) → y = 0) :
    Function.Injective (SmoothRep.hom
      (pairingContragredientHom γ (Representation.IntertwiningMap.id X.representation))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  apply hγ y
  intro x
  exact congrArg (fun ℓ : X.contragredient => ℓ.val x) hy

/-- Two one-sided pairings suffice: smooth duality gives a surjection from `Y` onto
`X̃` and an injection from `Y` into `X̃`. Finite length forces the latter to be onto. -/
private theorem dualIso_of_pairings (hG : CompactOpenCofinal G)
    {X Y : SmoothRep.{0, uG, uV} ℂ G} (hY : Y.HasFiniteLength) (hadm : Y.IsAdmissible)
    (γ₁ : InvariantBilinear.forms X.representation Y.representation (fun _ => (1 : ℂ)))
    (h₁ : ∀ x : X, (∀ y : Y, γ₁.val x y = 0) → x = 0)
    (γ₂ : InvariantBilinear.forms Y.representation X.representation (fun _ => (1 : ℂ)))
    (h₂ : ∀ y : Y, (∀ x : X, γ₂.val y x = 0) → y = 0) :
    Nonempty (Y ≅ X.contragredient) := by
  let γ₁' := InvariantBilinear.flipEquiv _ _ _ γ₁
  let a := pairingContragredientHom γ₁' (Representation.IntertwiningMap.id Y.representation)
  have ha : Function.Injective (SmoothRep.hom a) := pairingHom_injective γ₁' h₁
  have ha' := contragredientMap_surjective_of_injective_of_compact_cofinal hG
    X.isSmooth Y.contragredient.isSmooth (SmoothRep.hom a) ha
  let b := pairingContragredientHom γ₁ (Representation.IntertwiningMap.id X.representation)
  have hb : Function.Surjective (SmoothRep.hom b) := by
    intro ℓ
    obtain ⟨z, hz⟩ := ha' ℓ
    obtain ⟨y, rfl⟩ := (SmoothRep.smoothBidual_bijective hG Y hadm).2 z
    exact ⟨y, hz⟩
  let γ₂' := InvariantBilinear.flipEquiv _ _ _ γ₂
  let f := pairingContragredientHom γ₂' (Representation.IntertwiningMap.id X.representation)
  have hf : Function.Injective (SmoothRep.hom f) := pairingHom_injective γ₂' h₂
  let f₀ := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (SmoothRep.hom f)
  let b₀ := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (SmoothRep.hom b)
  have hf₀ : Function.Injective f₀ := hf
  have hb₀ : Function.Surjective b₀ := hb
  have hfin := IsFiniteLength.of_surjective hY hb₀
  obtain ⟨hnoeth, hart⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfin
  have hf₀' : Function.Surjective f₀ := by
    apply LinearMap.range_eq_top.mp
    by_contra h
    have hlt := Submodule.length_lt h
    have hle := Module.length_le_of_surjective b₀ hb₀
    have heq := (LinearEquiv.ofInjective f₀ hf₀).length_eq
    exact (not_lt_of_ge hle) (heq.trans_lt hlt)
  exact ⟨SmoothRep.mkIso ((SmoothRep.hom f).ofBijective ⟨hf, hf₀'⟩)⟩

end SmoothDuality

variable (F : LocalFieldPackage.{uF}) (T : F.TopologicalData)

/-- The pairing theorem for the mirabolic restrictions, expressed on the actual
`GL` derivatives. -/
private theorem gl_pairing_of_highest (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (M k : ℕ) (hk : 0 < k ∧ k ≤ M + 1) :
    letI := T.topology
    ∀ (A B : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (M + 1) F.Carrier)),
      Nontrivial ((generalLinearDerivative T ψ (M + 1) k hk.2).obj A) →
      (∀ (j : ℕ) (hj : j ≤ M + 1), k < j →
        Subsingleton ((generalLinearDerivative T ψ (M + 1) j hj).obj A)) →
      ∀ β : InvariantBilinear.forms ((generalLinearRestriction T M).obj A).representation
          ((generalLinearRestriction T M).obj B).representation
          (fun g => ((((T.determinantNorm (M + 1)) g.val : ℝ≥0) : ℝ) : ℂ)),
        (∀ a, (∀ b, β.val a b = 0) → a = 0) →
        ∃ γ : InvariantBilinear.forms
            ((generalLinearDerivative T ψ (M + 1) k hk.2).obj A).representation
            ((generalLinearDerivative T ψ (M + 1) k hk.2).obj B).representation (fun _ => (1 : ℂ)),
          ∀ a, (∀ b, γ.val a b = 0) → a = 0 := by
  let := T.topology
  intro A B hnt hvan β hβ
  rw [← mirabolicDerivativeOfOrder_restriction ψ M k hk A,
    ← mirabolicDerivativeOfOrder_restriction ψ M k hk B]
  refine mirabolicHighestDerivativePairing.{uF, max uF uV, max uF uV} F T ψ M _ _ k hk
    ?_ ?_ β hβ
  · rwa [mirabolicDerivativeOfOrder_restriction]
  · intro j hj hkj
    rw [mirabolicDerivativeOfOrder_restriction]
    exact hvan j hj.2 hkj

/-- An actual irreducible smooth representation is nonzero. -/
private theorem nontrivial_of_irreducible {G : Type uG} [Group G] [TopologicalSpace G]
    {A : SmoothRep.{0, uG, uV} ℂ G} (hA : A.representation.IsIrreducible) : Nontrivial A := by
  let := hA
  exact CuspidalSupport.nontrivial_of_isIrreducible A.representation

/-- Zelevinsky 1980, Theorem 8.1 (irreducibility assertion), over every nonarchimedean
local field. -/
theorem generalLinearHighestDerivativeIrreducibility :
    GeneralLinearHighestDerivativeIrreducibility.{uF, uV} F T := by
  let := T.topology
  let : ∀ r : ℕ, IsTopologicalGroup (GeneralLinear r F.Carrier) := T.generalLinearTopologicalGroup
  intro N hN ψ π hπ k hkN hkpos hnz hvanπ
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hk : 0 < k ∧ k ≤ M + 1 := ⟨hkpos, hkN⟩
  have hGN := compactOpen_cofinal_allFieldBZ F T (M + 1)
  have hπnt : Nontrivial π := nontrivial_of_irreducible hπ
  -- Realize `π` in an ordered product of segment socles.
  obtain ⟨-, -, d, -, hod, hsd, hsocd⟩ := multisegmentSocleExhaustion.{uF, uV} F T (M + 1) π hπ
  obtain ⟨-, j, hj, -⟩ := hsocd
  let f := SmoothRep.ofHom j
  have hf : Function.Injective (SmoothRep.hom f) := hj
  have hd0 : d.multisegment ≠ 0 := fun h => by
    have := eq_zero_of_multisegment_eq_zero d h
    omega
  -- The highest order is the total rank of `d`.
  have hkdef : k = (d.multisegment.map Segment.rank).sum := by
    obtain ⟨hkd, -, -, -, -, -, hvand, hntd⟩ := segmentProduct_step F T ψ d hod hsd hd0 _ rfl
    rcases lt_trichotomy k (d.multisegment.map Segment.rank).sum with hlt | heq | hgt
    · exact absurd (hvanπ _ hkd.2 hlt) (not_subsingleton_iff_nontrivial.mpr (hntd π f hf hπnt))
    · exact heq
    · have := hvand k hkN hgt
      have hinj := map_injective_of_exact
        (generalLinearDerivativeExactness.{uF, max uF uV} F T ψ (M + 1) k hkN) f hf
      exact absurd hinj.subsingleton (not_subsingleton_iff_nontrivial.mpr hnz)
  obtain ⟨_, d', hod', hsd', hd'ms, ⟨ed⟩, -, -⟩ := segmentProduct_step F T ψ d hod hsd hd0 k hkdef
  -- Realize `π' = |det| π̃` in an ordered product of segment socles.
  have hadm : π.IsAdmissible := (CuspidalSupport.cuspidalEmbedding.{uF, max uF uV} F T _ π hπ).1
  have hπdual : π.contragredient.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff hGN π hadm).mpr hπ
  let η := ProductDualTwist.absCharacter F T
  let π' := π.contragredient.twist (determinantCharacter T η (M + 1))
    (isOpen_ker_determinantCharacter T η (M + 1))
  have hπ'irr : π'.IsIrreducible := (SmoothRep.isIrreducible_twist_iff _ _ _).mpr hπdual
  have hπ'nt : Nontrivial π' := nontrivial_of_irreducible hπ'irr
  obtain ⟨-, -, c, -, hoc, hsc, hsocc⟩ := multisegmentSocleExhaustion.{uF, uV} F T (M + 1) π' hπ'irr
  obtain ⟨-, j', hj', -⟩ := hsocc
  let f' := SmoothRep.ofHom j'
  have hf' : Function.Injective (SmoothRep.hom f') := hj'
  have hc0 : c.multisegment ≠ 0 := fun h => by
    have := eq_zero_of_multisegment_eq_zero c h
    omega
  -- `π` pairs invariantly with `π̃`, so `π'` carries the chain along the levels of `d`.
  let γd : InvariantBilinear.forms π.representation π.contragredient.representation
      (fun _ => (1 : ℂ)) :=
    ⟨(smoothDualPairing π.representation).flip, fun g v ℓ => by
      change smoothDualPairing π.representation (smoothContragredient π.representation g ℓ)
          (π.representation g v) = 1 * smoothDualPairing π.representation ℓ v
      rw [one_mul, smoothDualPairing_invariant]⟩
  have hchd : DerivativeChain T ψ (levelSequence d.multisegment) (M + 1) π' :=
    (derivativeChain_twist_iff T ψ η _ π.contragredient).mpr
      (derivativeChain_of_pairing F T ψ (M + 1) d hod hsd f hf hπnt γd
        (fun v hv => eq_zero_of_forall_smoothDual hGN π v hv))
  -- `π'` pairs invariantly with `|det|⁻¹ π`, so `π` carries the chain along the levels of `c`.
  have hker : (η.toMonoidHom⁻¹).ker = η.toMonoidHom.ker := by
    ext x
    simp only [MonoidHom.mem_ker, MonoidHom.inv_apply, inv_eq_one]
  let ηinv : Induction.SmoothCharacter ℂ F.Carrierˣ :=
    ⟨η.toMonoidHom⁻¹, by rw [hker]; exact η.isOpen_ker⟩
  let B := π.twist (determinantCharacter T ηinv (M + 1))
    (isOpen_ker_determinantCharacter T ηinv (M + 1))
  let γc : InvariantBilinear.forms π'.representation B.representation (fun _ => (1 : ℂ)) :=
    ⟨smoothDualPairing π.representation, fun g (ℓ : SmoothDual π.representation) (v : π) => by
      change smoothDualPairing π.representation
          ((determinantCharacter T η (M + 1) g : ℂ) • smoothContragredient π.representation g ℓ)
          ((determinantCharacter T ηinv (M + 1) g : ℂ) • π.representation g v) =
        1 * smoothDualPairing π.representation ℓ v
      have hχ : (determinantCharacter T η (M + 1) g : ℂ) *
          (determinantCharacter T ηinv (M + 1) g : ℂ) = 1 := by
        simp only [ηinv, determinantCharacter, MonoidHom.comp_apply, MonoidHom.inv_apply,
          Units.mul_inv]
      simp only [map_smul, LinearMap.smul_apply, smoothDualPairing_invariant, smul_eq_mul]
      linear_combination (smoothDualPairing π.representation ℓ v) * hχ⟩
  have hchc : DerivativeChain T ψ (levelSequence c.multisegment) (M + 1) π :=
    (derivativeChain_twist_iff T ψ ηinv _ π).mp
      (derivativeChain_of_pairing F T ψ (M + 1) c hoc hsc f' hf' hπ'nt γc
        (fun ℓ hℓ => Subtype.ext (LinearMap.ext hℓ)))
  have hlevels : levelSequence c.multisegment = levelSequence d.multisegment :=
    levelSequence_eq_of_chains F T ψ (M + 1) c d hoc hsc hod hsd f' hf' f hf hchd hchc
  have hcons := (levelSequence_eq_cons hc0).symm.trans (hlevels.trans (levelSequence_eq_cons hd0))
  have hkc : k = (c.multisegment.map Segment.rank).sum := hkdef.trans (List.cons.inj hcons).1.symm
  obtain ⟨_, c', hoc', hsc', hc'ms, ⟨ec⟩, hvan, hnt⟩ :=
    segmentProduct_step F T ψ c hoc hsc hc0 k hkc
  have htail : levelSequence c'.multisegment = levelSequence d'.multisegment := by
    rw [hc'ms, hd'ms]
    exact (List.cons.inj hcons).2
  let D := generalLinearDerivative.{uF, max uF uV} T ψ (M + 1) k hkN
  let X := D.obj π
  let Y := D.obj π'
  have hX : Nontrivial X := hnz
  have hDex := generalLinearDerivativeExactness.{uF, max uF uV} F T ψ (M + 1) k hkN
  let iX : X ⟶ d'.induced := D.map f ≫ ed.hom
  let iY : Y ⟶ c'.induced := D.map f' ≫ ec.hom
  have hiX : Function.Injective (SmoothRep.hom iX) :=
    (iso_hom_injective ed).comp (map_injective_of_exact hDex f hf)
  have hiY : Function.Injective (SmoothRep.hom iY) :=
    (iso_hom_injective ec).comp (map_injective_of_exact hDex f' hf')
  change X.representation.IsIrreducible
  -- If the highest derivative lives on `GL_0`, it is a line.
  by_cases hzero : M + 1 - k = 0
  · have hline : ∀ (m : ℕ), m = 0 → ∀ e : SegmentProductDatum.{max uF uV, uF} T m,
        Module.finrank ℂ e.induced = 1 := by
      rintro m rfl e
      exact SegmentProductOrderedAssembly.finrank_zeroDatum e
    have h1 := hline _ hzero d'
    have hfin : FiniteDimensional ℂ d'.induced := Module.finite_of_finrank_eq_succ h1
    have hXfin : FiniteDimensional ℂ X :=
      Module.Finite.of_injective (SmoothRep.hom iX).toLinearMap hiX
    have hX1 : Module.finrank ℂ X ≤ 1 :=
      (LinearMap.finrank_le_finrank_of_injective (f := (SmoothRep.hom iX).toLinearMap) hiX).trans
        h1.le
    have hXpos : 0 < Module.finrank ℂ X := Module.finrank_pos
    exact Representation.isIrreducible_of_complex_finrank_eq_one _ (by omega)
  have hY : Nontrivial Y := hnt _ f' hf' hπ'nt
  have hvan' (j : ℕ) (hj : j ≤ M + 1) (hlt : k < j) :
      Subsingleton ((generalLinearDerivative T ψ (M + 1) j hj).obj π') := by
    have := hvan j hj hlt
    exact (map_injective_of_exact
      (generalLinearDerivativeExactness.{uF, max uF uV} F T ψ (M + 1) j hj) f' hf').subsingleton
  -- Evaluation against the twisted smooth dual is covariant by `|det|` on the mirabolic.
  let β : InvariantBilinear.forms ((generalLinearRestriction T M).obj π).representation
      ((generalLinearRestriction T M).obj π').representation
      (fun g => ((((T.determinantNorm (M + 1)) g.val : ℝ≥0) : ℝ) : ℂ)) :=
    ⟨(smoothDualPairing π.representation).flip, fun g v ℓ => by
      change smoothDualPairing π.representation
          ((realPowerCharacter T.normalizedAbsUnits 1 (GeneralLinear.determinant g.val) : ℂ) •
            smoothContragredient π.representation g.val ℓ) (π.representation g.val v) =
        _ * smoothDualPairing π.representation ℓ v
      rw [map_smul, LinearMap.smul_apply, smoothDualPairing_invariant, smul_eq_mul]
      simp only [coe_realPowerCharacter, Real.rpow_one]
      rfl⟩
  let β' := InvariantBilinear.flipEquiv _ _ _ β
  obtain ⟨γ₁, h₁⟩ := gl_pairing_of_highest.{uF, uV} F T ψ M k hk π π' hX
    hvanπ β (fun v hv => eq_zero_of_forall_smoothDual hGN π v hv)
  obtain ⟨γ₂, h₂⟩ := gl_pairing_of_highest.{uF, uV} F T ψ M k hk π' π hY hvan' β'
    (fun ℓ hℓ => Subtype.ext (LinearMap.ext hℓ))
  have hYfin : Y.HasFiniteLength :=
    Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective iY hiY
      (segmentSocleProduct_isFiniteLength T (by omega) c' hsc')
  have hYadm : Y.IsAdmissible := SmoothRep.isAdmissible_of_finiteLength_of_irreducible
    (fun A hA => (CuspidalSupport.cuspidalEmbedding.{uF, max uF uV} F T _ A hA).1) Y hYfin
  have hG := compactOpen_cofinal_allFieldBZ F T (M + 1 - k)
  obtain ⟨e⟩ := dualIso_of_pairings hG (X := X) (Y := Y) hYfin hYadm γ₁ h₁ γ₂ h₂
  -- A nonzero proper quotient would lose the chain on `d'` but retain it on `c'`.
  have hbot : (⊥ : Subrepresentation X.representation) ≠ ⊤ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    intro h
    have hmem : x ∈ (⊤ : Subrepresentation X.representation) := Submodule.mem_top
    rw [← h] at hmem
    exact hx ((Submodule.mem_bot ℂ).mp hmem)
  refine { exists_pair_ne := ⟨⊥, ⊤, hbot⟩, eq_bot_or_eq_top := ?_ }
  intro S
  by_contra! hS
  let V := X.subrepresentation S
  let W := X.quotient S
  let i := X.subtype S
  let q := X.mkQ S
  have hseq : IsShortExact i q := by
    refine ⟨SmoothRep.subtype_injective X S, SmoothRep.mkQ_surjective X S, ?_⟩
    change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  have hV : Nontrivial V := by
    by_contra! h
    apply hS.1
    apply Subrepresentation.toSubmodule_injective
    apply eq_bot_iff.mpr
    intro v hv
    let : Subsingleton S.toSubmodule := h
    exact (Submodule.mem_bot ℂ).mpr
      (congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : S.toSubmodule) 0))
  have hfail := not_derivativeChain_of_quotient F T ψ _ d' hod' hsd' iX hiX i q hseq hV
  let aW : W.contragredient ⟶ c'.induced := SmoothRep.contragredientHom q ≫ e.inv ≫ iY
  have haW : Function.Injective (SmoothRep.hom aW) :=
    (hiY.comp (iso_hom_injective e.symm)).comp
      (contragredientMap_injective_of_surjective (SmoothRep.hom q) hseq.surjective)
  have hWdual : Nontrivial W.contragredient := by
    have hW : Nontrivial W := by
      by_contra! h
      exact hS.2 (Subrepresentation.toSubmodule_injective
        (Submodule.Quotient.subsingleton_iff.mp h))
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : W.contragredient, ℓ.val w ≠ 0 := by
      by_contra! h
      exact hw (eq_zero_of_forall_smoothDual hG W w h)
    exact ⟨ℓ, 0, fun h => hℓ (congrArg (fun l : W.contragredient => l.val w) h)⟩
  let γW : InvariantBilinear.forms W.contragredient.representation W.representation
      (fun _ => (1 : ℂ)) :=
    ⟨smoothDualPairing W.representation, fun g ℓ w => by
      change smoothDualPairing W.representation (smoothContragredient W.representation g ℓ)
          (W.representation g w) = 1 * smoothDualPairing W.representation ℓ w
      rw [one_mul, smoothDualPairing_invariant]⟩
  have hkeep := derivativeChain_of_pairing F T ψ _ c' hoc' hsc' aW haW hWdual γW
    (fun ℓ hℓ => Subtype.ext (LinearMap.ext hℓ))
  rw [htail] at hkeep
  exact hfail hkeep

end Langlands.AllFieldBZ.Derivative

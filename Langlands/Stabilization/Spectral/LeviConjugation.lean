import Langlands.Stabilization.Spectral.LeviWeylAction

/-! # Changing the rational Levi representative in the discrete index -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral.LeviWeyl

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre GaloisPointComparison
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi LeviHeight

section Group

variable {H : Type*} [Group H] {Γ L K : Subgroup H} {θ : H ≃* H}
  (hθ : ∀ x ∈ Γ, θ x ∈ Γ) {g : H} (hg : g ∈ Γ)
  (hk : L.map (MulAut.conj g).toMonoidHom = K)

include hk in
private theorem mem_conj_iff (x : H) : x ∈ L ↔ g * x * g⁻¹ ∈ K := by
  rw [← hk, Subgroup.mem_map_equiv]
  rw [show (MulAut.conj g).symm (g * x * g⁻¹) = x from (MulAut.conj g).symm_apply_apply x]

include hθ hg hk in
private theorem mem_conj_normalizer (d : H) :
    d ∈ twistedNormalizer Γ L θ ↔ g * d * (θ g)⁻¹ ∈ twistedNormalizer Γ K θ := by
  have hΓ : d ∈ Γ ↔ g * d * (θ g)⁻¹ ∈ Γ := by
    refine ⟨fun hd => Γ.mul_mem (Γ.mul_mem hg hd) (Γ.inv_mem (hθ _ hg)), fun hd => ?_⟩
    simpa only [inv_mul_cancel_left, inv_mul_cancel_right] using
      Γ.mul_mem (Γ.inv_mem hg) (Γ.mul_mem hd (hθ _ hg))
  rw [mem_twistedNormalizer_iff, mem_twistedNormalizer_iff, hΓ]
  apply and_congr_right
  intro _
  conv_rhs => rw [(MulAut.conj g).surjective.forall]
  simp only [MulAut.conj_apply, ← mem_conj_iff hk, show ∀ x,
    g * d * (θ g)⁻¹ * θ (g * x * g⁻¹) * (g * d * (θ g)⁻¹)⁻¹ =
      g * (d * θ x * d⁻¹) * g⁻¹ from fun x => by simp only [map_mul, map_inv]; group]

/-- Transport the twisted normalizer from `L` to its rational conjugate `K`. -/
def conjugateNormalizer : twistedNormalizer Γ L θ ≃ twistedNormalizer Γ K θ :=
  ((Equiv.mulLeft g).trans (Equiv.mulRight (θ g)⁻¹)).subtypeEquiv
    (mem_conj_normalizer hθ hg hk)

/-- Change the rational representative of the Levi without choosing representatives
of its twisted normalizer classes. -/
def conjugateClass : TwistedClass Γ L θ ≃ TwistedClass Γ K θ :=
  Quotient.congr (conjugateNormalizer hθ hg hk) fun d e => by
    change e.val * d.val⁻¹ ∈ L ↔
      g * e.val * (θ g)⁻¹ * (g * d.val * (θ g)⁻¹)⁻¹ ∈ K
    rw [mem_conj_iff hk, show g * e.val * (θ g)⁻¹ * (g * d.val * (θ g)⁻¹)⁻¹ =
      g * (e.val * d.val⁻¹) * g⁻¹ by group]

theorem conjugateClass_mk (d : twistedNormalizer Γ L θ) :
    conjugateClass hθ hg hk ⟦d⟧ = ⟦conjugateNormalizer hθ hg hk d⟧ := rfl

end Group

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D D' : InductionData F G} {M N : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]
  (X : InducingParabolic D M) (Y : InducingParabolic D' N)

local notation "H" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "L" => parabolicLeviRationalImage F X.p X.l
local notation "K" => parabolicLeviRationalImage F Y.p Y.l
local notation "jA" => map F M G (X.l ≫ X.p)
local notation "kA" => map F N G (Y.l ≫ Y.p)

variable {g : AdelicGroupPoints F G} (hg : g ∈ AdelicGroupPoints.rationalSubgroup F G)
  (hk : (parabolicLeviRationalImage F X.p X.l).map (MulAut.conj g).toMonoidHom =
    parabolicLeviRationalImage F Y.p Y.l)
  {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G} (hθ : IsGeometricTwist θ)

omit [IsAffineHom G.X.hom] in
include hθ in
theorem rational_twist : ∀ x ∈ Γ, θ x ∈ Γ := by
  obtain ⟨t, ht⟩ := hθ.1
  rintro _ ⟨x, rfl⟩
  rw [ht]
  exact ⟨_, DFunLike.congr_fun (rational_naturality F G t.hom) x⟩

include hg hk in
private theorem conjugating_iso :
    ∃ e : M ≅ N, ∀ m, (kA) (map F M N e.hom m) = g * (jA) m * g⁻¹ := by
  obtain ⟨δ, rfl⟩ : ∃ δ, rational F G δ = g := hg
  obtain ⟨δ, rfl⟩ := (rationalCoeffEquiv F G).surjective δ
  let j := X.l ≫ X.p
  let k := Y.l ≫ Y.p
  have hj : IsClosedSubgroup j :=
    X.r.isCompatible.levi.isClosedSubgroup.comp X.r.isCompatible.parabolic.isClosedSubgroup
  have hK : IsClosedSubgroup k :=
    Y.r.isCompatible.levi.isClosedSubgroup.comp Y.r.isCompatible.parabolic.isClosedSubgroup
  obtain ⟨e, he⟩ := iso_of_principal_eq X.r.isCompatible.levi.isConnectedReductive
    Y.r.isCompatible.levi.isConnectedReductive _ k (hj.comp_iso (G.innerIso δ)) hK (by
      change _ = (K)
      refine Eq.trans ?_ hk
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨_, ⟨x, rfl⟩, ?_⟩
        change _ = map F M G (j ≫ (G.innerIso δ).hom) (rational F M x)
        rw [map_comp_apply_of_hom j, map_innerIso_hom]
        rfl
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨x, ?_⟩
        change map F M G (j ≫ (G.innerIso δ).hom) (rational F M x) = _
        rw [map_comp_apply_of_hom j, map_innerIso_hom]
        rfl)
  refine ⟨e, fun m => ?_⟩
  change map F N G k (map F M N e.hom m) = _
  rw [← map_comp_apply_of_hom, he, map_comp_apply_of_hom j, map_innerIso_hom]

private def dualIso (e : M ≅ N) : RealCharacterDual F M ≃ₗ[ℝ] RealCharacterDual F N where
  toLinearMap := realCharacterDualMap F M N e.hom
  invFun := realCharacterDualMap F N M e.inv
  left_inv v := by
    change realCharacterDualMap F _ _ e.inv (realCharacterDualMap F _ _ e.hom v) = _
    rw [realCharacterDualMap_comp_apply, e.hom_inv_id, realCharacterDualMap_id_apply]
  right_inv v := by
    change realCharacterDualMap F _ _ e.hom (realCharacterDualMap F _ _ e.inv v) = _
    rw [realCharacterDualMap_comp_apply, e.inv_hom_id, realCharacterDualMap_id_apply]

private def changeChart (e : M ≅ N) : (Fin X.n → ℝ) ≃ₗ[ℝ] (Fin Y.n → ℝ) :=
  (heightChart X).symm.trans ((dualIso e).trans (heightChart Y))

private theorem changeChart_height (e : M ≅ N) (m : AdelicGroupPoints F M) :
    changeChart X Y e (height X m) = height Y (map F M N e.hom m) := by
  rw [← heightChart_log, ← heightChart_log, characterLog_map]
  simp only [changeChart, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

private theorem changeChart_central (e : M ≅ N)
    (he : ∀ m, (kA) (map F M N e.hom m) = g * (jA) m * g⁻¹) :
    (centralHeights X).map (changeChart X Y e).toLinearMap = centralHeights Y := by
  have hmem (m : AdelicGroupPoints F M) :
      (kA) (map F M N e.hom m) ∈ canonicalSubgroup F G ↔ (jA) m ∈ canonicalSubgroup F G := by
    rw [he]
    have hc {x : H} (hx : x ∈ canonicalSubgroup F G) (a : H) : a * x * a⁻¹ = x := by
      rw [Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G hx) a, mul_inv_cancel_right]
    constructor
    · intro h
      rwa [← hc h g⁻¹, show g⁻¹ * (g * (jA) m * g⁻¹) * g⁻¹⁻¹ = (jA) m by group] at h
    · intro h
      rwa [hc h]
  rw [centralHeights, centralHeights, Submodule.map_span, Set.image_image]
  congr 1
  ext v
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨_, (hmem m).mpr hm, (changeChart_height X Y e m).symm⟩
  · rintro ⟨n, hn, rfl⟩
    let m := map F N M e.inv n
    have hm : map F M N e.hom m = n := by
      dsimp only [m]
      rw [← map_comp_apply_of_hom, e.inv_hom_id]
      simp only [map_apply, affinePointsTarget_apply, Grp.id_hom_hom, Category.comp_id]
    refine ⟨m, (hmem m).mp (by rw [hm]; exact hn), ?_⟩
    change changeChart X Y e (height X m) = height Y n
    rw [changeChart_height, hm]

include hθ hg hk in
/-- A single change of height coordinates intertwines every pair of corresponding
twisted normalizer actions and carries the ambient height space to itself. -/
theorem exists_conjugating_chart :
    ∃ E : (Fin X.n → ℝ) ≃ₗ[ℝ] (Fin Y.n → ℝ),
      (centralHeights X).map E.toLinearMap = centralHeights Y ∧
      ∀ d ∈ twistedNormalizer Γ L θ, ∀ v,
        E (action X θ d v) = action Y θ (g * d * (θ g)⁻¹) (E v) := by
  obtain ⟨e, he⟩ := conjugating_iso X Y hg hk
  refine ⟨changeChart X Y e, changeChart_central X Y e he, fun d hd v => ?_⟩
  obtain ⟨s, hs, -⟩ := exists_action_on_dual X hθ hd
  have hy := (mem_conj_normalizer (rational_twist hθ) hg hk d).mp hd
  obtain ⟨m, hm⟩ := (positiveCentreLogEquiv F M X.r.isCompatible.levi.isConnectedReductive).surjective
    (Multiplicative.ofAdd ((heightChart X).symm v))
  rw [positiveCentreLogEquiv_apply] at hm
  change characterLog F M m.val = (heightChart X).symm v at hm
  have hv : v = height X m.val := by
    rw [← heightChart_log, hm, LinearEquiv.apply_symm_apply]
  rw [hv, (action_spec X ((leviHeightAction X θ hθ).2 d hd).1).2 _ _ (hs _),
    changeChart_height, changeChart_height]
  symm
  apply (action_spec Y ((leviHeightAction Y θ hθ).2 _ hy).1).2
  rw [he, he, hs, adjoint_apply, adjoint_apply, map_mul, map_mul, map_inv]
  group

include hg hk hθ in
/-- The signed quotient determinant is independent of the parabolic presentation
and of the rational representative of the Levi. -/
theorem classDet_conjugate (q : TwistedClass Γ L θ) :
    (leviDatum X θ).classDet q =
      (leviDatum Y θ).classDet (conjugateClass (rational_twist hθ) hg hk q) := by
  obtain ⟨E, hc, ha⟩ := exists_conjugating_chart X Y hg hk hθ
  induction q using Quotient.inductionOn with
  | h d =>
  let Q := Submodule.Quotient.equiv _ _ E hc
  have hcomm (x : Fin X.n → ℝ) :
      E ((action X θ d.val - 1) x) = (action Y θ (g * d.val * (θ g)⁻¹) - 1) (E x) := by
    rw [LinearMap.sub_apply, map_sub, LinearMap.sub_apply, ha d.val d.property,
      Module.End.one_apply, Module.End.one_apply]
  change (leviDatum X θ).det d.val = (leviDatum Y θ).det (g * d.val * (θ g)⁻¹)
  rw [LeviDatum.det, LeviDatum.det, quotientDet, quotientDet]
  erw [← LinearMap.det_conj _ Q]
  congr 1
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Q.surjective y
  erw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  refine Submodule.Quotient.induction_on _ x (fun z => ?_)
  exact congrArg (centralHeights Y).mkQ (hcomm z)

/-- Transport of the actual regular index along rational conjugation of Levi images. -/
def conjugateRegular : RegularClass (leviDatum X θ) ≃ RegularClass (leviDatum Y θ) :=
  (conjugateClass (rational_twist hθ) hg hk).subtypeEquiv fun q => by
    rw [classDet_conjugate X Y hg hk hθ]

theorem coefficient_conjugate (q : RegularClass (leviDatum X θ)) :
    (leviDatum X θ).coefficient q.val =
      (leviDatum Y θ).coefficient (conjugateRegular X Y hg hk hθ q).val := by
  let T := conjugateClass (rational_twist hθ) hg hk
  have : Nonempty (TwistedClass Γ L θ) := ⟨q.val⟩
  have : Nonempty (TwistedClass Γ K θ) := ⟨T q.val⟩
  have hw : weylOrder Γ L = weylOrder Γ K := by
    rw [← nat_card_twistedClass (θ := θ), ← nat_card_twistedClass (θ := θ)]
    exact Nat.card_congr T
  change (weylOrder Γ L : ℝ)⁻¹ * |(leviDatum X θ).classDet q.val|⁻¹ =
    (weylOrder Γ K : ℝ)⁻¹ * |(leviDatum Y θ).classDet (T q.val)|⁻¹
  rw [hw]
  exact congrArg (fun x : ℝ => (weylOrder Γ K : ℝ)⁻¹ * |x|⁻¹)
    (classDet_conjugate X Y hg hk hθ q.val)

theorem classDet_conjugateRegular (q : RegularClass (leviDatum X θ)) :
    (leviDatum X θ).classDet q.val =
      (leviDatum Y θ).classDet (conjugateRegular X Y hg hk hθ q).val :=
  classDet_conjugate X Y hg hk hθ q.val

local notation "idG" => MulEquiv.refl (H)

open Langlands.TraceFormula.Ordinary

/-- Regroup a semistandard sum using the regular classes of the individual
presentations. Only agreement of the complex values under transport is assumed. -/
theorem sum_presented_associates [Fintype (SemistandardConjugate X)]
    [Fintype (RegularWeyl X)] [Fintype (RegularClass (leviDatum X idG))]
    {P : SemistandardConjugate X → GroupScheme (Spec (CommRingCat.of F))}
    [∀ j, IsAffine (P j).X.left] [∀ j, LocallyOfFiniteType (P j).X.hom]
    (Z : ∀ j, InducingParabolic D' (P j))
    [∀ j, Fintype (RegularClass (leviDatum (Z j) idG))]
    (c : SemistandardConjugate X → H) (hc : ∀ j, c j ∈ Γ)
    (hz : ∀ j, (L).map (MulAut.conj (c j)).toMonoidHom =
      parabolicLeviRationalImage F (Z j).p (Z j).l)
    (a : ∀ j, RegularClass (leviDatum (Z j) idG) → ℂ)
    (b : RegularClass (leviDatum X idG) → ℂ)
    (ha : ∀ j q, a j (conjugateRegular X (Z j) (hc j) (hz j)
      (isGeometricTwist_refl F G) q) = b q) :
    (∑ j, ∑ r : RegularClass (leviDatum (Z j) idG),
      ((internalOrder X : ℂ) * (ambientOrder X : ℂ)⁻¹ *
        (↑|(leviDatum (Z j) idG).classDet r.val| : ℂ)⁻¹) * a j r) =
      ∑ q, ((leviDatum X idG).coefficient q.val : ℂ) * b q := by
  refine Eq.trans ?_ (sum_associates X (fun _ w => b (regularEquiv X w)) b (fun _ _ => rfl))
  apply Finset.sum_congr rfl
  intro j _
  symm
  let T := conjugateRegular X (Z j) (hc j) (hz j) (isGeometricTwist_refl F G)
  refine Fintype.sum_equiv ((regularEquiv X).trans T) _ _ fun w => ?_
  have hd : weylDet X w.val =
      (leviDatum (Z j) idG).classDet (T (regularEquiv X w)).val :=
    (weylDet_eq X w.val).trans (classDet_conjugateRegular X (Z j) (hc j) (hz j)
      (isGeometricTwist_refl F G) (regularEquiv X w))
  have hv : a j (T (regularEquiv X w)) = b (regularEquiv X w) := ha j _
  rw [Equiv.trans_apply, hd, hv]

end Langlands.Stabilization.Spectral.LeviWeyl

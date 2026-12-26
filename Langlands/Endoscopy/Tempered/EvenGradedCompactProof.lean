import Langlands.Endoscopy.Tempered.EvenGradedCompactStatement
import Langlands.Endoscopy.Tempered.GradedTransportProof
import Langlands.Endoscopy.Classical.EvenOrthogonalNonsplitIwasawaProof
import Langlands.Endoscopy.Classical.EvenOrthogonalSplitIwasawaProof
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof
import Langlands.LocalField.Normalization.Proof

/-! # Filtration quotients in even special orthogonal type -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal
open _root_.Matrix QuotientIntegration Tempered Generic MatrixModel
open MatrixModel.Comparison GeneralLinear SelfDualBlocks
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
namespace EvenCompact

variable {m : ℕ} {F : Type} [Field F]

/-- The full orthogonal group of the split antidiagonal form `splitGram m` on the coordinates
`Coord m`, as the unitary group of that form for the identity involution. -/
abbrev orth (m : ℕ) (F : Type) [Field F] :=
  UnitaryGroup.ofForm (AlgHom.id F F) (splitGram m : GeneralLinear _ F).val

private theorem orth_iff (x : GeneralLinear (SplitBC.size .sp (m+1)) F) :
    x ∈ orth m F ↔ SelfDualBlocks.twist (splitGram m) x = x := by
  rw [twist_eq_self_iff]
  rfl

/-- Isotropic flag coordinates for `orth m F`: the standard coordinate vectors paired by the
split form `splitForm F m`, with `m + 1` hyperbolic pairs and no anisotropic part. -/
def axes (m : ℕ) (F : Type) [Field F] :
    IsotropicFlagCoordinates (orth m F) F (SplitBC.size .sp (m + 1)) (m+1)
      (UnitaryGroup.ringInvo (AlgHom.id F F) (involutive_algHomId F)) 1 where
  ρ := (orth m F).subtype
  B := splitForm F m
  size := by rw [size_sp]
  axis i _ x := by rw [splitForm_single_left]
  invariant g := (twist_splitGram_iff _).mp ((orth_iff _).mp g.property)

/-- A vector vanishing at every paired coordinate of the split form is zero. -/
theorem hyperbolic_middle (z : Coord m → F)
    (h : ∀ j : Coord m, j.val < m+1 → z j = 0 ∧ z j.rev = 0) : z = 0 := by
  funext j
  by_cases hj : j.val < m+1
  · exact (h j hj).1
  · simpa using (h j.rev (by rw [val_rev_coord]; omega)).2

/-- The split antidiagonal form is nondegenerate. -/
theorem hyperbolic_nondeg : (splitForm F m).Nondegenerate := by
  intro v hv
  funext j
  simpa [splitForm_single_right] using hv (Pi.single j.rev 1)

/-- The integral points of `orth m F` reduce isotropic lines in the coordinates `axes m F`. -/
theorem hyperbolic_reduce [CharZero F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) : (axes m F).ReducesLines
      ((GeneralLinearGroup.integralSubgroup (Coord m) v.integer).comap (orth m F).subtype) := by
  intro i hi z hz hzz hvan
  change splitForm F m z z = 0 at hzz
  by_cases hlt : i.val < m
  · obtain ⟨κ, htw, -, hint, hflag, hkill⟩ := exists_reduce v hlt hz hzz hvan
    exact ⟨⟨⟨κ, (orth_iff κ).mpr htw⟩, hint⟩, hflag, fun j hj => hkill j hj.ne'⟩
  have he : i.val = m := by omega
  have hhigh (j : Coord m) (hj : m+1 < j.val) : z j = 0 := by
    have := val_lt_coord j
    simpa using (hvan j.rev (by rw [Fin.lt_def, val_rev_coord]; omega)).2
  rw [splitForm_of_low z z hhigh hhigh, mul_comm (z (mid' m)), ← two_mul] at hzz
  have hor := mul_eq_zero.mp ((mul_eq_zero.mp hzz).resolve_left (by norm_num))
  rcases hor with hl | hr
  · let s : GeneralLinear (SplitBC.size .sp (m+1)) F := swapMatrix m
    have hs : s ∈ orth m F := (orth_iff s).mpr twist_swapMatrix
    have hint : s ∈ GeneralLinearGroup.integralSubgroup (Coord m) v.integer :=
      mem_integralSubgroup_of_invariant v.integer ((twist_splitGram_iff _).mp ((orth_iff _).mp hs))
        (fun x y => monomial_one_mem_subring _ _ x y)
    refine ⟨⟨⟨s, hs⟩, hint⟩, ?_, ?_⟩
    · change s ∈ initialFlag F _ i.val
      rw [mem_initialFlag_iff]
      intro x y hy hxy
      by_contra hne
      have hh := isMiddleBlock_swapMatrix x y hne
      rw [Fin.lt_def] at hxy
      omega
    · intro j hj
      change (s.val *ᵥ z) j = 0
      rw [show s = swapMatrix m from rfl, swapMatrix, monomial_mulVec_apply]
      simp only [Pi.one_apply, Units.val_one, one_mul, Equiv.symm_swap]
      rw [Fin.lt_def] at hj
      by_cases hj' : j = mid' m
      · rw [hj', Equiv.swap_apply_right, hl]
      · rw [Equiv.swap_apply_of_ne_of_ne (ne_mid_iff.mpr (by omega)) hj']
        exact hhigh j (by have := ne_mid'_iff.mp hj'; omega)
  · refine ⟨1, by rw [Subgroup.coe_one, map_one]; exact one_mem _, ?_⟩
    intro j hj
    change ((1 : GeneralLinear (SplitBC.size .sp (m+1)) F).val *ᵥ z) j = 0
    rw [Units.val_one, one_mulVec]
    by_cases hj' : j = mid' m
    · exact hj'.symm ▸ hr
    · rw [Fin.lt_def] at hj
      exact hhigh j (by have := ne_mid'_iff.mp hj'; omega)

variable [CharZero F] {d : Fˣ}
/-- For nonsquare `d`, an isotropic vector of `gramForm m d` vanishing at the first `m` pairs
is zero. -/
theorem anisotropic_middle (hd : ∀ r : F, r ^ 2 ≠ d.val) (z : Coord m → F)
    (hz : gramForm m d z z = 0)
    (h : ∀ j : Coord m, j.val < m → z j = 0 ∧ z j.rev = 0) : z = 0 := by
  have he : halfPair m z z = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with ha
    · rw [(h a ha).1, zero_mul]
    · rfl
  rw [gramForm_self, he, zero_add] at hz
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  have hr : z (mid' m) = 0 := by
    by_contra hn
    apply hd (z (mid m) / z (mid' m))
    rw [div_pow, heq, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have hl : z (mid m) = 0 := by simpa [hr] using heq
  apply hyperbolic_middle
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
  · exact h j hj
  · rw [show j = mid m from Fin.ext hj, rev_mid]
    exact ⟨hl, hr⟩

/-- The form `gramForm m d` is nondegenerate. -/
theorem anisotropic_nondeg : (gramForm m d).Nondegenerate := by
  intro x hx
  funext j
  let Q := gramUnit m d
  have h := hx ((Q⁻¹).val *ᵥ Pi.single j 1)
  change x ⬝ᵥ Q.val *ᵥ ((Q⁻¹).val *ᵥ Pi.single j 1) = 0 at h
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec, dotProduct_single, mul_one] at h
  exact h

omit [CharZero F] in
/-- Reindexing by `coordEquiv m` intertwines matrix-vector multiplication. -/
theorem reindex_mul (A : Matrix (Index m) (Index m) F) (v : Space m F) :
    transport m F (A *ᵥ v) = reindex (coordEquiv m) (coordEquiv m) A *ᵥ transport m F v := by
  rw [reindex_apply, submatrix_mulVec_equiv]
  have he : transport m F v ∘ (coordEquiv m).symm.symm = v := funext fun i => transport_apply _ _
  rw [he]
  rfl

/-- Reindexing by `coordEquiv m` carries the Gram pairing of `gram m d` to `gramForm m d`. -/
theorem reindex_form (x y : Space m F) :
    gramForm m d (transport m F x) (transport m F y) = x ⬝ᵥ gram m d *ᵥ y := by
  change transport m F x ⬝ᵥ (gramUnit m d).val *ᵥ transport m F y = _
  rw [gramUnit_eq, ← reindex_mul]
  unfold dotProduct
  exact Fintype.sum_equiv (coordEquiv m).symm _ _ (fun _ => rfl)

private theorem reindex_open [TopologicalSpace F] [IsTopologicalRing F] (m : ℕ) (d : Fˣ) :
    ∃ f : evenPoints m d →* points m d, Topology.IsOpenEmbedding f ∧
      ∀ g v, transport m F (g.val.val *ᵥ v) = (f g).val.val *ᵥ transport m F v := by
  let a := (reindexAlgEquiv F F (coordEquiv m)).toRingEquiv.toMulEquiv
  let e := Units.mapEquiv a
  have he (g : (Matrix (Index m) (Index m) F)ˣ) :
      (e g).val = reindex (coordEquiv m) (coordEquiv m) g.val := rfl
  have hm (g : (Matrix (Index m) (Index m) F)ˣ) : e g ∈ points m d ↔ g ∈ evenPoints m d := by
    rw [mem_points_iff, twist_eq_self_iff, MonoidHom.mem_ker, Units.ext_iff,
      Matrix.GeneralLinearGroup.val_det_apply, Units.val_one, he, det_reindex_self, gramUnit_eq]
    have h : (reindex (coordEquiv m) (coordEquiv m) g.val)ᵀ =
        reindex (coordEquiv m) (coordEquiv m) (g.valᵀ) := rfl
    rw [h]
    simp only [reindex_apply, submatrix_mul_equiv]
    let u : Matrix (Index m) (Index m) F ≃ Matrix (Coord m) (Coord m) F :=
      reindex (coordEquiv m) (coordEquiv m)
    change (u (g.valᵀ * gram m d * g.val) = u (gram m d) ∧ g.val.det = 1) ↔ _
    rw [u.injective.eq_iff]
    rfl
  let f := (e.toMonoidHom.comp (evenPoints m d).subtype).codRestrict (points m d)
    (fun g => (hm g.val).mpr g.property)
  refine ⟨f, ⟨?_, ?_⟩, fun g v => reindex_mul g.val.val v⟩
  · have ha : Continuous a.toMonoidHom := continuous_id.matrix_reindex _ _
    have hb : Continuous a.symm.toMonoidHom := continuous_id.matrix_submatrix (coordEquiv m) (coordEquiv m)
    let E : (Matrix (Index m) (Index m) F)ˣ ≃ₜ GeneralLinear (SplitBC.size .sp (m+1)) F :=
      ⟨e.toEquiv, Units.continuous_map ha, Units.continuous_map hb⟩
    exact (Topology.IsEmbedding.subtypeVal.of_comp_iff (f := ⇑f)).mp
      (E.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  · have hf : Function.Surjective f := by
      intro g
      obtain ⟨x, hx⟩ := e.surjective g.val
      exact ⟨⟨x, (hm x).mp (hx.symm ▸ g.property)⟩, Subtype.ext hx⟩
    rw [Set.range_eq_univ.mpr hf]
    exact isOpen_univ

/-- For a square root `r` of `d`, the inverse wing basis carries `gramForm m d` to the split
form. -/
theorem wing_form (r : {r : F // r ^ 2 = d.val}) (x y : Coord m → F) :
    let B := wingBasis m r.val (wing_ne_zero r)
    splitForm F m ((B⁻¹).val *ᵥ x) ((B⁻¹).val *ᵥ y) = gramForm m d x y := by
  intro B
  have h := congrArg Units.val (wingBasis_twist_form (m := m) (d := d) (wing_ne_zero r) r.property)
  rw [← map_inv, Units.val_mul, Units.val_mul, inverseTranspose_coe, inv_inv] at h
  change B.valᵀ * (gramUnit m d).val * B.val = (splitGram m : GeneralLinear _ F).val at h
  change ((B⁻¹).val *ᵥ x) ⬝ᵥ (splitGram m : GeneralLinear _ F).val *ᵥ ((B⁻¹).val *ᵥ y) =
    x ⬝ᵥ (gramUnit m d).val *ᵥ y
  rw [← h, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec y, Units.mul_inv,
    one_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, Units.mul_inv, one_mulVec]

omit [CharZero F] in
private theorem conj_vec (B g : GeneralLinear (SplitBC.size .sp (m+1)) F) (v : Coord m → F) :
    (B⁻¹).val *ᵥ (g.val *ᵥ v) = (B⁻¹ * g * B).val *ᵥ ((B⁻¹).val *ᵥ v) := by
  rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, mulVec_mulVec v B.val (B⁻¹).val,
    Units.mul_inv, one_mulVec, mulVec_mulVec]

section Padic
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{0} p) {d : K.Carrierˣ}

private theorem orth_compact (m : ℕ) : IsCompact
    (((GeneralLinearGroup.integralSubgroup (Coord m) (ValuativeRel.valuation K.Carrier).integer).comap
      (orth m K.Carrier).subtype) : Set (orth m K.Carrier)) := by
  have hO : IsCompact ((ValuativeRel.valuation K.Carrier).integer : Set K.Carrier) :=
    IsNonarchimedeanLocalField.isCompact_closedBall K.Carrier 1
  have hc : IsClosed (orth m K.Carrier : Set (GeneralLinear (SplitBC.size .sp (m+1)) K.Carrier)) := by
    let U := (splitGram m : GeneralLinear _ K.Carrier).val
    change IsClosed {g : GeneralLinear (SplitBC.size .sp (m+1)) K.Carrier |
      g.valᵀ * U * g.val = U}
    exact isClosed_eq ((Units.continuous_val.matrix_transpose.mul continuous_const).mul
      Units.continuous_val) continuous_const
  exact hc.isClosedEmbedding_subtypeVal.isCompact_preimage
    (GeneralLinearGroup.isCompact_integralSubgroup (Coord m) _ hO)

private theorem wing_open (m : ℕ) (r : {r : K.Carrier // r ^ 2 = d.val}) :
    ∃ f : points m d →* orth m K.Carrier, Topology.IsOpenEmbedding f ∧
      ∀ g, (f g).val = wingRep K r g := by
  let f := (wingRep (m := m) K r).codRestrict (orth m K.Carrier)
    (fun g => (orth_iff _).mpr (wingRep_mem K r g).1)
  let B := wingBasis m r.val (wing_ne_zero r)
  let E := (Homeomorph.mulLeft B⁻¹).trans (Homeomorph.mulRight B)
  refine ⟨f, ⟨?_, ?_⟩, fun _ => rfl⟩
  · have he : (Subtype.val ∘ f) = (E ∘ (points m d).subtype) :=
      funext fun g => wingRep_apply K r g
    apply (Topology.IsEmbedding.subtypeVal.of_comp_iff (f := ⇑f)).mp
    rw [he]
    exact E.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  · let _ := SplitBC.padic_charZero K
    have hr : Set.range f = {x : orth m K.Carrier | x.val.val.det ≠ -1} := by
      ext x
      constructor
      · rintro ⟨g, rfl⟩
        change (wingRep K r g).val.det ≠ -1
        rw [(wingRep_mem K r g).2]
        norm_num
      · intro hx
        have ht := (orth_iff _).mp x.property
        have hd := (det_eq_one_or_of_twist ht).resolve_right hx
        have hg : B * x.val * B⁻¹ ∈ points m d := by
          unfold B
          rw [conj_mem_points_iff, wingBasis_twist_form (wing_ne_zero r) r.property,
            MonoidHom.mem_ker]
          refine ⟨ht, Units.ext ?_⟩
          rw [Matrix.GeneralLinearGroup.val_det_apply, hd, Units.val_one]
        refine ⟨⟨_, hg⟩, Subtype.ext ?_⟩
        change wingRep K r ⟨_, hg⟩ = x.val
        rw [wingRep_apply]
        simp [B, mul_assoc]
    rw [hr]
    exact isOpen_ne_fun (Units.continuous_val.comp continuous_subtype_val).matrix_det continuous_const

set_option maxHeartbeats 1200000 in
private theorem canonical (m : ℕ) (d : K.Carrierˣ) (W : ℤ → Submodule K.Carrier (Index m → K.Carrier))
    (ht : (⨆ i, W i) = ⊤) (hi : iSupIndep W)
    (ho : ∀ i j, i + j ≠ 0 → ∀ x ∈ W i, ∀ y ∈ W j, x ⬝ᵥ gram m d *ᵥ y = 0) :
    ∃ P : Subgroup (evenPoints m d), (∀ g, g ∈ P ↔ g.val.val ∈ weightMaps W 0) ∧
      CompactSpace (LeftQuotient P) := by
  let _ := SplitBC.padic_charZero K
  obtain ⟨f, hf, he⟩ := reindex_open m d
  have horth : ∀ i j, i + j ≠ 0 → ∀ x ∈ W i, ∀ y ∈ W j,
      gramForm m d (transport m K.Carrier x) (transport m K.Carrier y) = 0 := by
    intro i j hij x hx y hy
    rw [reindex_form]
    exact ho i j hij x hx y hy
  by_cases hs : ∃ r : K.Carrier, r ^ 2 = d.val
  · let r : {r : K.Carrier // r ^ 2 = d.val} := ⟨hs.choose, hs.choose_spec⟩
    obtain ⟨u, hu, hw⟩ := wing_open K m r
    let B := wingBasis m r.val (wing_ne_zero r)
    let T := (transport m K.Carrier).trans (GeneralLinearGroup.toLin B⁻¹).toLinearEquiv
    have hT (v : Space m K.Carrier) : T v = (B⁻¹).val *ᵥ transport m K.Carrier v := rfl
    refine gradedTransport (evenPoints m d).subtype (axes m K.Carrier) (u.comp f) T
      (hu.comp hf) ?_ _ (orth_compact K m) (hyperbolic_reduce _) hyperbolic_nondeg
      (fun z _ => hyperbolic_middle z) W ht hi ?_
    · intro g v
      change T (g.val.val *ᵥ v) = (u (f g)).val.val *ᵥ T v
      rw [hT, he, hw, wingRep_apply, hT]
      exact conj_vec B (f g).val _
    · intro i j hij x hx y hy
      change splitForm K.Carrier m (T x) (T y) = 0
      rw [hT, hT]
      exact (wing_form r (transport m K.Carrier x) (transport m K.Carrier y)).trans (horth i j hij x hx y hy)
  · push Not at hs
    exact gradedTransport (evenPoints m d).subtype (flagCoordinates m d) f (transport m K.Carrier)
      hf he (normModel K m hs) (isCompact_normModel K m hs) (reducesLines hs)
      anisotropic_nondeg (anisotropic_middle hs) W ht hi horth

end Padic
end EvenCompact

/-- Compactness for arbitrary discriminant, in the topology of the given local field. -/
theorem evenGradedCompact : EvenGradedCompactStatement := by
  intro p _ K T F m d W ht hi ho
  rw [T.topology_eq_canonicalModule.trans K.canonicalTopologicalData.topology_eq_canonicalModule.symm]
  exact EvenCompact.canonical K m d W ht hi ho

end Langlands.Endoscopy.EvenOrthogonal

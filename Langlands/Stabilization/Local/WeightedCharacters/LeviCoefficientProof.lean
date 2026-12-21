import Langlands.Stabilization.Local.WeightedCharacters.LeviCoefficient
import Langlands.Endoscopy.Weighted.LeviCenterProductProof
import Langlands.Endoscopy.Weighted.DualNeutralAnnihilatorProof

/-! # Comparing the two barred centre orders -/

noncomputable section

namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Stabilization.Coefficient
open Multiplicative

universe u

section Coordinates

variable {K G : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem neutral_set (M : Subgroup K) :
    (neutral M : Set K) = connectedComponentIn (M : Set K) 1 := by
  rw [connectedComponentIn_eq_image M.one_mem]
  rfl

private theorem neutral_sub (M : Subgroup K) : neutral M ≤ M := by
  rintro _ ⟨z, _, rfl⟩
  exact z.property

/-- Under continuous torus coordinates the image of the neutral subgroup
lies in the neutral subgroup of the image. -/
private theorem map_dualNeutral {H : BasedDatum.{0,0,0}} (U : Subgroup (DualTorus H))
    (f : DualTorus H →* K) (hf : @Continuous _ _ (evaluationTopology H.Y) _ f) :
    (dualNeutral H U).map f ≤ neutral (U.map f) := by
  let ev : U → H.Y → ℂˣ := fun t y => t.val (ofAdd y)
  let : TopologicalSpace U := TopologicalSpace.induced ev inferInstance
  let : TopologicalSpace (DualTorus H) := evaluationTopology H.Y
  have hv : Continuous (Subtype.val : U → DualTorus H) := by
    apply (continuous_induced_rng (f := fun t : DualTorus H => fun y => t (ofAdd y))).mpr
    exact (show Continuous ev from continuous_induced_dom)
  let p : U → U.map f := fun t => ⟨f t.val, t.val, t.property, rfl⟩
  have hp : Continuous p := (hf.comp hv).subtype_mk _
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨p z, ?_, rfl⟩
  change p z ∈ connectedComponent (1 : U.map f)
  have hp1 : p 1 = 1 := Subtype.ext (map_one f)
  rw [← hp1]
  exact hp.image_connectedComponent_subset 1 ⟨z, hz, rfl⟩

private theorem finite_image_components {H : BasedDatum.{0,0,0}}
    (U : Subgroup (DualTorus H)) (hU : IsTorusKernel H U)
    (f : DualTorus H →* K) (hf : @Continuous _ _ (evaluationTopology H.Y) _ f) :
    (neutral (U.map f)).relIndex (U.map f) ≠ 0 := by
  have hfin : (dualNeutral H U).relIndex U ≠ 0 := by
    obtain ⟨A, rfl⟩ := hU
    exact (dualNeutralAnnihilator H A).2.relIndex_ne_zero
  rw [← Subgroup.relIndex_comap]
  exact mt (Subgroup.relIndex_eq_zero_of_le_left
    (Subgroup.map_le_iff_le_comap.mp (map_dualNeutral U f hf))) hfin

/-- Transport the fixed-centre product formula to the matrix realization. -/
private theorem coordinates {ι : K →* G} {M : Subgroup K} {Z : Subgroup G}
    (hc : Continuous ι) (h : HasFixedCentreCoordinates ι M Z) :
    Z ≤ M.map ι ∧ (neutral Z).relIndex Z ≠ 0 ∧
    ∀ x ∈ M.map ι, ∃ z ∈ Z, ∃ t ∈ (neutral M).map ι, z * t = x := by
  obtain ⟨H, U, V, f, hp, hf, rfl, rfl⟩ := h
  obtain ⟨_, hV, hle, hprod⟩ := leviCenterProduct H U V hp
  refine ⟨Subgroup.map_mono (Subgroup.map_mono hle), ?_, ?_⟩
  · rw [Subgroup.map_map]
    let : TopologicalSpace (DualTorus H) := evaluationTopology H.Y
    exact finite_image_components V hV _ (hc.comp hf)
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨v, hv, t, ht, rfl⟩ := Subgroup.mem_sup.mp (hprod.le hu)
    exact ⟨ι (f v), ⟨f v, ⟨v, hv, rfl⟩, rfl⟩, ι (f t),
      ⟨f t, map_dualNeutral U f hf ⟨t, ht, rfl⟩, rfl⟩, by rw [map_mul, map_mul]⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- If every left coset has a representative in `J`, restricting to `J`
preserves the relative index. No normality in the matrix group is needed. -/
private theorem relIndex_representatives (H : Subgroup G) {J M : Subgroup G} (h : J ≤ M)
    (hs : ∀ m ∈ M, ∃ j ∈ J, j⁻¹ * m ∈ H) : H.relIndex J = H.relIndex M := by
  let e := Subgroup.quotientSubgroupOfEmbeddingOfLE H h
  refine Nat.card_congr (Equiv.ofBijective e ⟨e.injective, ?_⟩)
  refine Quotient.ind' fun m => ?_
  obtain ⟨j, hj, hjm⟩ := hs m.val m.property
  refine ⟨QuotientGroup.mk (⟨j, hj⟩ : J), ?_⟩
  exact QuotientGroup.eq.mpr hjm

end Coordinates

section MatrixCentres

variable {W : Type u} [Group W] [TopologicalSpace W] {L R : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {b : W → ComplexGL R.n} (D : EndoscopicDatum L a)
  (E : EndoscopicDatum R b)

omit [TopologicalSpace W] in
/-- Commutation with an extension tests both the centre of the kernel and
invariance under a single lift of each element of the quotient. -/
private theorem centralizes_lifts {G : Type} [Group G] {P : Subgroup (G × W)} {z : G}
    (hz : z ∈ Subgroup.centralizer (P.comap (MonoidHom.inl G W) : Set G))
    (hl : ∀ w : W, ∃ y ∈ P, y.2 = w ∧ y.1 * z = z * y.1) :
    MonoidHom.inl G W z ∈ Subgroup.centralizer (P : Set (G × W)) := by
  intro x hx
  obtain ⟨y, hy, hw, h⟩ := hl x.2
  have hyx : x.1 * y.1⁻¹ ∈ P.comap (MonoidHom.inl G W) := by
    change (x.1 * y.1⁻¹, (1 : W)) ∈ P
    have : (x.1 * y.1⁻¹, (1 : W)) = x * y⁻¹ := Prod.ext rfl (by simp [hw])
    rw [this]
    exact P.mul_mem hx (P.inv_mem hy)
  refine Prod.ext ?_ (by simp)
  change x.1 * z = z * x.1
  have hxy : Commute (x.1 * y.1⁻¹) z := hz _ hyx
  have hyz : Commute y.1 z := h
  simpa only [inv_mul_cancel_right] using (hxy.mul_left hyz).eq

omit [TopologicalSpace W] in
private theorem fixed_central {G : Type} [Group G] {P : Subgroup (G × W)} {z : G}
    (h : MonoidHom.inl G W z ∈ Subgroup.centralizer (P : Set (G × W))) :
    z ∈ Subgroup.centralizer (P.comap (MonoidHom.inl G W) : Set G) :=
  fun x hx => congrArg Prod.fst (h (MonoidHom.inl G W x) hx)

omit [TopologicalSpace W] in
private theorem fixedG_centre (L : TwistedMatrixLGroup W) :
    fixedG L ≤ center L.toMatrixLGroup := fun _ hz => ⟨hz.1, fixed_central hz.2⟩

private theorem fixedH_centre : fixedH D ≤ centreH D :=
  fun _ hz => ⟨hz.1, fixed_central hz.2⟩

/-- On the dual centre, commuting with the twisted element is equivalent to
commuting with the twist. -/
private theorem commute_twist {z : ComplexGL L.n} (hz : z ∈ center L.toMatrixLGroup) :
    D.s * z = z * D.s ↔ z ∈ Subgroup.centralizer {L.twist} := by
  have h : Commute (D.s * L.twist⁻¹) z := hz.2 _ D.s_mem
  constructor
  · intro hs
    have hs' : Commute D.s z := hs
    have he := (h.inv_left.mul_left hs').eq
    rw [Subgroup.mem_centralizer_singleton_iff]
    simpa only [mul_inv_rev, inv_inv, inv_mul_cancel_right] using he.symm
  · intro ht
    have ht' : Commute L.twist z := ht _ rfl
    simpa only [inv_mul_cancel_right] using (h.mul_left ht').eq

private theorem fixed_inter_twist : fixedG L ⊓ fixedH D ≤ twistFixed L := by
  intro z hz
  exact ⟨hz.1, (commute_twist D (fixedG_centre L hz.1)).mp (D.commute_s_of_mem_dual hz.2.1)⟩

private theorem neutral_twist_le : neutral (twistFixed L) ≤ fixedH D := by
  intro z hz
  have h := neutral_sub _ hz
  refine ⟨D.mem_dual_iff.mpr ?_, fun x hx => h.1.2 x (D.le hx)⟩
  have hz' : z ∈ (neutral (twistFixed L) : Set _) := hz
  rw [neutral_set] at hz'
  refine connectedComponentIn_mono 1 ?_ hz'
  intro y hy
  exact ⟨hy.1.1, (commute_twist D (fixedG_centre L hy.1)).mpr hy.2⟩

private theorem neutral_endoscopic_le (hD : D.IsElliptic) : neutral (fixedH D) ≤ fixedG L := by
  intro z hz
  have h := neutral_sub _ hz
  have hz' : z ∈ (neutral (fixedH D) : Set _) := hz
  rw [neutral_set] at hz'
  have hc : z ∈ center L.toMatrixLGroup := by
    apply hD
    refine connectedComponentIn_mono 1 ?_ hz'
    exact fun y hy => ⟨hy.1, fun x hx => (hy.2 x hx).symm⟩
  refine ⟨hc.1, centralizes_lifts hc.2 ?_⟩
  obtain ⟨c, _, hcs⟩ := D.split
  intro w
  exact ⟨c w, D.le (hcs w).1, (hcs w).2, congrArg Prod.fst (h.2 (c w) (hcs w).1)⟩

/-- Elements of the connected fixed Levi centre lie in the ambient endoscopic
dual and centralize lifts of every element of the Weil group there. -/
private theorem on_neutral {ι : ComplexGL R.n →* ComplexGL L.n}
    (he : ∀ x ∈ E.group, (ι x.1, x.2) ∈ D.group)
    {z : ComplexGL L.n} (hz : z ∈ (neutral (twistFixed R)).map ι) :
    z ∈ D.dual ∧ ∀ w : W, ∃ y ∈ D.group, y.2 = w ∧ y.1 * z = z * y.1 := by
  obtain ⟨t, ht, rfl⟩ := hz
  have ht' := neutral_twist_le E ht
  refine ⟨he (MonoidHom.inl _ W t) ht'.1, ?_⟩
  obtain ⟨c, _, hc⟩ := E.split
  intro w
  refine ⟨(ι (c w).1, (c w).2), he _ (hc w).1, (hc w).2, ?_⟩
  have heq : (c w).1 * t = t * (c w).1 := congrArg Prod.fst (ht'.2 _ (hc w).1)
  exact (map_mul ι _ _).symm.trans ((congrArg ι heq).trans (map_mul ι _ _))

private theorem intersections {ι : ComplexGL R.n →* ComplexGL L.n}
    (he : ∀ x ∈ E.group, (ι x.1, x.2) ∈ D.group) :
    let T := (neutral (twistFixed R)).map ι
    center L.toMatrixLGroup ⊓ T ≤ centreH D ∧
    center L.toMatrixLGroup ⊓ T = twistFixed L ⊓ T ∧
    centreH D ⊓ T = fixedH D ⊓ T := by
  intro T
  refine ⟨?_, le_antisymm ?_ (inf_le_inf_right _ (inf_le_left.trans (fixedG_centre L))),
    le_antisymm ?_ (inf_le_inf_right _ (fixedH_centre D))⟩
  · intro z hz
    exact ⟨(on_neutral D E he hz.2).1, fun x hx => hz.1.2 x (D.dual_le hx)⟩
  · intro z hz
    obtain ⟨hd, hl⟩ := on_neutral D E he hz.2
    have hl' : ∀ w : W, ∃ y ∈ L.group, y.2 = w ∧ y.1 * z = z * y.1 := by
      intro w
      obtain ⟨y, hy, hw⟩ := hl w
      exact ⟨y, D.le hy, hw⟩
    exact ⟨⟨⟨hz.1.1, centralizes_lifts hz.1.2 hl'⟩,
      (commute_twist D hz.1).mp (D.commute_s_of_mem_dual hd)⟩, hz.2⟩
  · intro z hz
    exact ⟨⟨hz.1.1, centralizes_lifts hz.1.2 (on_neutral D E he hz.2).2⟩, hz.2⟩

end MatrixCentres

/-- Two applications of the representative criterion compare the barred
orders. `C` and `B` are the ambient and endoscopic fixed centres, `F` and
`P` the Levi centres, and `T` the neutral part of the twist-fixed Levi centre. -/
private theorem centre_index {G : Type} [Group G] (C B F P T : Subgroup G)
    (hCF : C ≤ F) (hBP : B ≤ P) (hTF : T ≤ F)
    (hTP : T ≤ P) (hCP : C ⊓ P ≤ B)
    (hp : ∀ p ∈ P, ∃ z ∈ B, ∃ t ∈ F, z * t = p)
    (hk : ∀ k ∈ F ⊓ B, ∃ z ∈ C, ∃ t ∈ T, z * t = k) :
    C.relIndex B = (C ⊓ T).relIndex (B ⊓ T) * F.relIndex P := by
  have h₁ : F.relIndex B = F.relIndex P := by
    apply relIndex_representatives F hBP
    intro p h
    obtain ⟨z, hz, t, ht, rfl⟩ := hp p h
    exact ⟨z, hz, by rwa [inv_mul_cancel_left]⟩
  have h₂ : C.relIndex (B ⊓ T) = C.relIndex (F ⊓ B) := by
    apply relIndex_representatives C (le_inf (inf_le_right.trans hTF) inf_le_left)
    intro k h
    obtain ⟨z, hz, t, ht, heq⟩ := hk k⁻¹ ((F ⊓ B : Subgroup G).inv_mem h)
    have hzt : z * t ∈ B := heq.symm ▸ B.inv_mem h.2
    have hzB : z ∈ B :=
      hCP ⟨hz, by simpa using P.mul_mem (hBP hzt) (P.inv_mem (hTP ht))⟩
    have htB : t ∈ B := by simpa using B.mul_mem (B.inv_mem hzB) hzt
    refine ⟨t⁻¹, ⟨B.inv_mem htB, T.inv_mem ht⟩, ?_⟩
    have he : k = t⁻¹ * z⁻¹ := by rw [← mul_inv_rev, heq, inv_inv]
    rw [he, inv_mul_cancel_left]
    exact C.inv_mem hz
  have h₃ : (C ⊓ T).relIndex (B ⊓ T) = C.relIndex (B ⊓ T) := by
    rw [← Subgroup.inf_relIndex_right (C ⊓ T), inf_assoc, inf_of_le_right
      (show B ⊓ T ≤ T from inf_le_right), Subgroup.inf_relIndex_right]
  rw [h₃, h₂, ← h₁, Subgroup.relIndex_inf_mul_relIndex, inf_of_le_left hCF]

/-- Mœglin–Waldspurger X.4.1, corollary of the fixed-centre lemma. -/
theorem leviCoefficient : LeviCoefficientStatement.{u} := by
  intro W _ _ L R a b D E ι hi hc hD hE he hG hH T A B
  obtain ⟨hCX, _, hX⟩ := coordinates hc hG
  obtain ⟨hBP, hfin, hP⟩ := coordinates hc hH
  obtain ⟨hinc, hA, hB⟩ := intersections D E he
  let F := (fixedG R).map ι
  let P := (fixedH E).map ι
  have hXF : (twistFixed R).map ι ≤ F := Subgroup.map_mono inf_le_left
  have hTF : T ≤ F := (Subgroup.map_mono (neutral_sub _)).trans hXF
  have hTP : T ≤ P := Subgroup.map_mono (neutral_twist_le E)
  have hCP : twistFixed L ⊓ P ≤ fixedH D := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hz.2
    exact ⟨he (MonoidHom.inl _ W y) hy.1, fun x hx => hz.1.1.2 x (D.le hx)⟩
  have hFP : F ⊓ P ≤ (twistFixed R).map ι := by
    rw [show F ⊓ P = (fixedG R ⊓ fixedH E).map ι from (Subgroup.map_inf _ _ ι hi).symm]
    exact Subgroup.map_mono (fixed_inter_twist E)
  have hb : barredCentreOrder D = (twistFixed L).relIndex (fixedH D) := by
    unfold barredCentreOrder
    rw [← Subgroup.inf_relIndex_right (fixedG L), ← Subgroup.inf_relIndex_right (twistFixed L)]
    exact congrArg (fun U : Subgroup (ComplexGL L.n) => U.relIndex (fixedH D))
      (le_antisymm (le_inf (fixed_inter_twist D) inf_le_right)
        (inf_le_inf_right _ inf_le_left))
  have hord : barredCentreOrder D = A.relIndex B * barredCentreOrder E := by
    rw [hb, show A = _ from hA, show B = _ from hB,
      show barredCentreOrder E = F.relIndex P from
        (Subgroup.relIndex_map_map_of_injective _ _ hi).symm]
    refine centre_index _ _ _ _ _ (hCX.trans hXF) hBP hTF hTP hCP ?_ ?_
    · intro p hp
      obtain ⟨z, hz, t, ht, heq⟩ := hP p hp
      exact ⟨z, hz, t, Subgroup.map_mono (neutral_endoscopic_le E hE) ht, heq⟩
    · intro k hk
      exact hX k (hFP ⟨hk.1, hBP hk.2⟩)
  have hne : barredCentreOrder D ≠ 0 :=
    mt (Subgroup.relIndex_eq_zero_of_le_left (neutral_endoscopic_le D hD)) hfin
  rw [hord, mul_ne_zero_iff] at hne
  refine ⟨hinc, hne.1, hord, ?_⟩
  have hn : (barredCentreOrder E : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hne.2
  rw [iLevi, ite_eq_left hD, hord, Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hn, mul_one]

end Langlands.Stabilization.Local.WeightedCharacters

import Langlands.Geometry.Building.TameDescent.FixedPointRootDepth

/-! # Weighted restricted root filtrations at extended depths -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

namespace DepthIndex

@[simp] theorem nsmul_ord (n : ℕ) (r : ℝ) :
    n • ord r = ord ((n : ℝ) * r) := by
  simpa only [ordAddMonoidHom_apply, nsmul_eq_mul] using
    (ordAddMonoidHom.map_nsmul n r).symm

theorem nsmul_strict (n : ℕ) (hn : 0 < n) (r : ℝ) :
    n • strict r = strict ((n : ℝ) * r) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ih, strict_add_strict, strict_inj]
    push_cast
    ring

theorem nsmul_top (n : ℕ) (hn : 0 < n) : n • (⊤ : DepthIndex) = ⊤ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [succ_nsmul, DepthIndex.add_top]

end DepthIndex

namespace KPApartmentData

variable {k : Type u} [Field k]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {H : GroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ H} [Mono i.hom.hom.left] [IsAffineHom H.X.hom]
  {ω : kˣ → ℝ} (D : KPApartmentData i ω)
  (y : D.Apartment) (q : S ⟶ T) (α : characterLattice S)

/-- The weighted depth filtration on the positive restriction fibre of `α`.
Every upper root restricting to `m • α` is taken at depth `m • d`. -/
def torusRestrictedDepthFiltration (d : DepthIndex) : Subgroup (rationalPoints H) :=
  ⨆ b : characterLattice T, ⨆ (_ : b ∈ relativeRoots i) (m : ℕ)
    (_ : 0 < m) (_ : q ≫ b = m • α), D.depthFiltration y b (m • d)

@[simp] theorem torusRestrictedDepthFiltration_ord (r : ℝ) :
    D.torusRestrictedDepthFiltration y q α (DepthIndex.ord r) =
      torusRestrictedRootDepthSubgroup y.isValuation q α r := by
  unfold torusRestrictedDepthFiltration torusRestrictedRootDepthSubgroup
  simp only [DepthIndex.nsmul_ord, depthFiltration_ord]
  rfl

/-- Strict weighted depths are the directed union of ordinary weighted depths
above the given real number. -/
theorem torusRestrictedDepthFiltration_strict (r : ℝ) :
    D.torusRestrictedDepthFiltration y q α (DepthIndex.strict r) =
      ⨆ s : Set.Ioi r, torusRestrictedRootDepthSubgroup y.isValuation q α s := by
  apply le_antisymm
  · refine iSup_le fun b => iSup_le fun hb => iSup_le fun m =>
      iSup_le fun hm => iSup_le fun he => ?_
    rw [DepthIndex.nsmul_strict m hm, depthFiltration_strict, filtrationPlus]
    refine iSup_le fun t => ?_
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have ht : (m : ℝ) * r < (t : ℝ) := t.property
    let s : Set.Ioi r := ⟨(t : ℝ) / m, (lt_div_iff₀ hmR).2 (by
      rwa [mul_comm r (m : ℝ)])⟩
    have hst : (m : ℝ) * (s : ℝ) = t := by
      change (m : ℝ) * ((t : ℝ) / m) = t
      field_simp
    apply le_iSup_of_le s
    unfold torusRestrictedRootDepthSubgroup
    refine le_iSup_of_le b (le_iSup_of_le hb (le_iSup_of_le m
      (le_iSup_of_le hm (le_iSup_of_le he ?_))))
    rw [hst]
    exact le_rfl
  · refine iSup_le fun s => iSup_le fun b => iSup_le fun hb => iSup_le fun m =>
      iSup_le fun hm => iSup_le fun he => ?_
    refine le_iSup_of_le b (le_iSup_of_le hb (le_iSup_of_le m
      (le_iSup_of_le hm (le_iSup_of_le he ?_))))
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have hs : DepthIndex.strict ((m : ℝ) * r) ≤ DepthIndex.ord ((m : ℝ) * s) :=
      DepthIndex.strict_le_ord.mpr (mul_lt_mul_of_pos_left s.property hmR)
    rw [DepthIndex.nsmul_strict m hm]
    change D.filtration y b ((m : ℝ) * s) ≤ _
    rw [← depthFiltration_ord]
    exact D.depthFiltration_antitone y b hs

@[simp] theorem torusRestrictedDepthFiltration_top :
    D.torusRestrictedDepthFiltration y q α ⊤ = ⊥ := by
  refine le_bot_iff.mp (iSup_le fun b => iSup_le fun hb => iSup_le fun m =>
    iSup_le fun hm => iSup_le fun he => ?_)
  rw [DepthIndex.nsmul_top m hm, depthFiltration_top]

theorem torusRestrictedDepthFiltration_antitone :
    Antitone (D.torusRestrictedDepthFiltration y q α) := by
  intro d e hde
  refine iSup_le fun b => iSup_le fun hb => iSup_le fun m =>
    iSup_le fun hm => iSup_le fun he => ?_
  exact le_iSup_of_le b (le_iSup_of_le hb (le_iSup_of_le m
    (le_iSup_of_le hm (le_iSup_of_le he
      (D.depthFiltration_antitone y b (nsmul_le_nsmul_right hde m))))))

theorem torusRestrictedRootDepthSubgroup_directed (r : ℝ) :
    Directed (· ≤ ·)
      (fun s : Set.Ioi r => torusRestrictedRootDepthSubgroup y.isValuation q α s) :=
  fun s t => ⟨min s t,
    torusRestrictedRootDepthSubgroup_antitone y.isValuation q α (min_le_left s t),
    torusRestrictedRootDepthSubgroup_antitone y.isValuation q α (min_le_right s t)⟩

end KPApartmentData

namespace MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (BG : BuildingData F G) (BH : BuildingData F H)
  (c : G ⟶ H) (h : rationalPoints H) (q : BG.S ⟶ BH.S)
  (a : BG.Apartment →ᵃ[ℝ] BH.Apartment)
  (htor : CommGroupScheme.groupHom q ≫ BH.i ≫ (H.innerIso h).hom = BG.i ≫ c)
  (emb : BG.ReducedBuilding → BH.ReducedBuilding)
  (hI : Function.Injective emb)
  (he : ∀ g x, emb (g • x) = rationalPoints.map c g • emb x)
  (ha : ∀ x, emb (BG.apartmentMap x) = h • BH.apartmentMap (a x))
  (hroots : ∀ b ∈ relativeRoots BH.i, q ≫ b ∈ relativeRoots BG.i)

include htor hI he ha hroots in
/-- The weighted root-depth comparison holds for ordinary, strict, and infinite depths. -/
theorem depthFiltration_eq_comap_torusRestricted
    (hc : IsClosedSubgroup c) (x : BG.Apartment) (α : relativeRoots BG.i) (d : DepthIndex) :
    BG.apartment.depthFiltration x α d =
      (BH.apartment.torusRestrictedDepthFiltration (a x) q α d).comap
        (rationalPoints.map (c ≫ (H.innerIso h).inv)) := by
  have hcmp := filtration_eq_comap_restrictedRootDepth BG BH c h q a htor emb hI he ha
    hc hroots x α
  induction d using DepthIndex.ind with
  | ord r =>
    rw [KPApartmentData.depthFiltration_ord, KPApartmentData.torusRestrictedDepthFiltration_ord]
    exact hcmp r
  | strict r =>
    rw [KPApartmentData.depthFiltration_strict, KPApartmentData.filtrationPlus,
      KPApartmentData.torusRestrictedDepthFiltration_strict]
    let : Nonempty (Set.Ioi r) := ⟨⟨r + 1, show r < r + 1 by linarith⟩⟩
    have hlo : Directed (· ≤ ·) (fun s : Set.Ioi r => BG.apartment.filtration x α s) :=
      fun s t => ⟨min s t, BG.apartment.filtration_antitone x α (min_le_left s t),
        BG.apartment.filtration_antitone x α (min_le_right s t)⟩
    have hhi := BH.apartment.torusRestrictedRootDepthSubgroup_directed (a x) q α.val r
    ext g
    rw [Subgroup.mem_comap, Subgroup.mem_iSup_of_directed hlo, Subgroup.mem_iSup_of_directed hhi]
    exact exists_congr fun s => by rw [hcmp s, Subgroup.mem_comap]
  | top =>
    rw [KPApartmentData.depthFiltration_top, KPApartmentData.torusRestrictedDepthFiltration_top]
    let j := c ≫ (H.innerIso h).inv
    change (⊥ : Subgroup (rationalPoints G)) = (rationalPoints.map j).ker
    let : Mono j.hom.hom.left := (hc.comp_iso (H.innerIso h).symm).mono
    let : Mono j.hom.hom := Over.mono_of_mono_left _
    exact (MonoidHom.ker_eq_bot _ (fun _ _ hg => (cancel_mono j.hom.hom).mp hg)).symm

end MaximalUnramified

end Langlands.Geometry.Building

import Langlands.Stabilization.Ordinary.Spectral.LevelCoverage

/-! Enlarging sets of places in the projected test space. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary CentralFibre

namespace Langlands.Stabilization.Ordinary.Spectral

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {A : CentralDatum F G} {L M N : A.Level}

local notation "B" => AdelicGroupPoints F G
local notation "Bf" => FiniteAdelicGroupPoints F G

/-- The outside subgroup at the larger set of places is exactly the
projection of the smaller level's subgroup, and embeds back into it. -/
structure Enlarges (L M : A.Level) : Prop where
  le : L.V ⊆ M.V
  project : ∀ k ∈ L.K, awayPart F G M.V k.val ∈ M.K
  embed : ∀ k ∈ M.K, ∃ j ∈ L.K, j.val = k.val

namespace Enlarges

theorem trans (h : Enlarges L M) (h' : Enlarges M N) : Enlarges L N where
  le := h.le.trans h'.le
  project k hk := by
    simpa only [awayPart_mono F G M.V h'.le] using h'.project _ (h.project k hk)
  embed k hk := by
    obtain ⟨j, hj, he⟩ := h'.embed k hk
    obtain ⟨i, hi, hi'⟩ := h.embed j hj
    exact ⟨i, hi, hi'.trans he⟩

/-- A single lower bound on the new places suffices for all earlier levels
using the same fixed finite compact open subgroup. -/
theorem eventually_of_outsideLevel (A : CentralDatum F G)
    {U : OpenSubgroup Bf} (hu : IsCompact (U : Set Bf)) :
    ∀ᶠ W : Finset (Place F) in atTop, ∀ L M : A.Level, L.V ⊆ W → M.V = W →
      L.K = outsideLevel U L.V → M.K = outsideLevel U M.V → Enlarges L M := by
  classical
  have hh : (1 : B) ∈ finite F G ⁻¹' (U : Set Bf) := by
    change finite F G 1 ∈ U
    rw [map_one]
    exact U.one_mem
  filter_upwards [eventually_awayPart_mem (hu.image (ofFinite F G).continuous)
    (U.isOpen.preimage (finite F G).continuous) hh,
    eventually_ge_atTop (Finset.univ.image (Sum.inl : InfinitePlace F → Place F))]
    with W hw ha L M hV hM hL hK
  subst W
  refine ⟨hV, ?_, ?_⟩
  · intro k hk
    rw [hL] at hk
    rw [hK]
    have he : awayPart F G M.V (ofFinite F G (finite F G k.val)) = awayPart F G M.V k.val := by
      apply Subtype.ext
      apply ext_atPlace F G
      intro v
      by_cases hv : v ∈ M.V
      · rw [(mem_awaySubgroup F G M.V).mp (awayPart F G M.V _).property _ hv,
          (mem_awaySubgroup F G M.V).mp (awayPart F G M.V _).property _ hv]
      rw [atPlace_awayPart_of_notMem F G M.V hv, atPlace_awayPart_of_notMem F G M.V hv]
      rcases v with v | v
      · exact (hv (ha (Finset.mem_image_of_mem _ (Finset.mem_univ v)))).elim
      · change atFinitePlace F G v _ = atFinitePlace F G v _
        rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite, finite_ofFinite]
    rw [← he]
    exact hw _ ⟨_, hk, rfl⟩
  · intro k hk
    rw [hK] at hk
    rw [hL]
    exact ⟨⟨k.val, (mem_awaySubgroup F G L.V).mpr fun v hv =>
      (mem_awaySubgroup F G M.V).mp k.property v (hV hv)⟩, hk, rfl⟩

theorem support (h : Enlarges L M) (g : L.space) {x : domain A.Z}
    (hx : (L.adelic g).val x ≠ 0) :
    awayPart F G M.V x.val ∈ (M.K : Set (awaySubgroup F G M.V)) *
      (awayCenter M.V A.Z : Set (awaySubgroup F G M.V)) := by
  rw [L.adelic_apply, extend_apply] at hx
  obtain ⟨k, hk, z, hz, he⟩ := mem_mul_of_awayUnit_ne_zero (right_ne_zero_of_mul hx)
  change k * z = awayPart F G L.V x.val at he
  have hz' : awayPart F G M.V z.val ∈ awayCenter M.V A.Z :=
    A.Z.mul_mem (A.Z.inv_mem (M.split z.val hz)) hz
  refine ⟨_, h.project k hk, _, hz', ?_⟩
  have hr := congrArg Prod.snd (map_mul (placesDecomposition F G M.V).symm k.val z.val)
  change awayPart F G M.V (k * z).val = awayPart F G M.V k.val * awayPart F G M.V z.val at hr
  rw [he, awayPart_mono F G L.V h.le] at hr
  exact hr.symm

theorem right_mul (h : Enlarges L M) (g : L.space) (x : domain A.Z)
    {k : awaySubgroup F G M.V} (hk : k ∈ M.K) :
    (L.adelic g).val (x * ofNormOne A.Z ⟨k.val, level_mem_normOne M hk⟩) =
      (L.adelic g).val x := by
  obtain ⟨j, hj, he⟩ := h.embed k hk
  have hm : awayPart F G L.V (x.val * k.val) = awayPart F G L.V x.val * j := by
    rw [← he]
    have hr := congrArg Prod.snd (map_mul (placesDecomposition F G L.V).symm x.val j.val)
    have hj' : awayPart F G L.V j.val = j := by
      apply Subtype.ext
      change (ofPlaces F G L.V (atPlaces F G L.V j.val))⁻¹ * j.val = j.val
      rw [show atPlaces F G L.V j.val = 1 from j.property, map_one, inv_one, one_mul]
    exact hr.trans (congrArg (awayPart F G L.V x.val * ·) hj')
  have ht : atPlaces F G L.V (x.val * k.val) = atPlaces F G L.V x.val := by
    rw [← he, map_mul, show atPlaces F G L.V j.val = 1 from j.property, mul_one]
  have ha := isBiInvariant_awayUnit (ζ := A.ζ.comp (awayInclusion L.V A.Z))
    (awayCenter_central L.V A.Z A.central) L.unramified 1 L.K.one_mem j hj
    (awayPart F G L.V x.val)
  rw [one_mul] at ha
  rw [L.adelic_apply, extend_apply, extend_apply]
  exact congrArg₂ (· * ·) (congrArg (extendByZero _ _) ht)
    ((congrArg (awayUnit _ _ _) hm).trans ha)

theorem extend_slice (h : Enlarges L M) (g : L.space) :
    extend M.V A.Z M.K A.ζ (fun p => (L.adelic g).val (levelInclusion M p)) =
      (L.adelic g).val := by
  funext x
  rw [extend_apply]
  by_cases hw : awayPart F G M.V x.val ∈ (M.K : Set (awaySubgroup F G M.V)) *
      (awayCenter M.V A.Z : Set (awaySubgroup F G M.V))
  · obtain ⟨k, hk, w, hw, he⟩ := hw
    let z : awayCenter M.V A.Z := ⟨w, hw⟩
    let a := awayInclusion M.V A.Z z
    let t : normOneSubgroup F G := ⟨k.val, level_mem_normOne M hk⟩
    have hx : ofPlaces F G M.V (atPlaces F G M.V x.val) * (k.val * w.val) = x.val := by
      exact (congrArg (fun y : awaySubgroup F G M.V =>
        ofPlaces F G M.V (atPlaces F G M.V x.val) * y.val) he).trans
          ((placesDecomposition F G M.V).apply_symm_apply x.val)
    have hp : atPlaces F G M.V x.val ∈ localDomain M.V A.Z := by
      have hm := (domain A.Z).mul_mem (ofNormOne A.Z t).property (ofCentral A.Z a).property
      change ofPlaces F G M.V (atPlaces F G M.V x.val) ∈ domain A.Z
      exact ((domain A.Z).mul_mem_cancel_right hm).mp (hx.symm ▸ x.property)
    rw [extendByZero_of_mem _ hp, ← he,
      awayUnit_mul (ζ := A.ζ.comp (awayInclusion M.V A.Z)) M.unramified hk z, mul_comm]
    let p : localDomain M.V A.Z := ⟨_, hp⟩
    have he' : ofCentral A.Z a * (levelInclusion M p * ofNormOne A.Z t) = x := by
      apply Subtype.ext
      change a.val * (ofPlaces F G M.V p.val * k.val) = x.val
      rw [← Subgroup.mem_center_iff.mp (A.central a.property), mul_assoc]
      exact hx
    calc
      _ = (A.ζ a : ℂ)⁻¹ * (L.adelic g).val (levelInclusion M p * ofNormOne A.Z t) :=
        congrArg ((A.ζ a : ℂ)⁻¹ * ·) (h.right_mul g _ hk).symm
      _ = (L.adelic g).val (ofCentral A.Z a * (levelInclusion M p * ofNormOne A.Z t)) :=
        ((L.adelic_mem g).2.1 ⟨ofCentral A.Z a, a.property⟩ _).symm
      _ = _ := congrArg _ he'
  · rw [awayUnit_eq_zero hw, mul_zero]
    exact (of_not_not fun hn => hw (h.support g hn)).symm

variable [LocallyOfFiniteType G.X.hom]

/-- Enlarge a projected test by restricting its adelic extension to the
new set of places. -/
def enlarge (h : Enlarges L M) (hd : IsClosed (domain A.Z : Set B)) :
    L.space →ₗ[ℂ] M.space where
  toFun g := ⟨fun p => (L.adelic g).val (levelInclusion M p), by
    rw [M.mem_space]
    refine ⟨?_, L.lift g, (L.project_lift g).trans (h.extend_slice g).symm⟩
    have hh := levelSlice_mem_continuous M hd (L.lift g)
    unfold levelSlice at hh
    rwa [L.project_lift] at hh⟩
  map_add' g g' := Subtype.ext (funext fun p =>
    congrArg (fun a : A.project.range => a.val (levelInclusion M p)) (map_add L.adelic g g'))
  map_smul' r g := Subtype.ext (funext fun p =>
    congrArg (fun a : A.project.range => a.val (levelInclusion M p)) (map_smul L.adelic r g))

variable (h : Enlarges L M)

@[simp] theorem adelic_enlarge (hd : IsClosed (domain A.Z : Set B)) (g : L.space) :
    M.adelic (h.enlarge hd g) = L.adelic g := Subtype.ext (h.extend_slice g)

@[simp] theorem lift_enlarge (hd : IsClosed (domain A.Z : Set B)) (g : L.space) :
    M.lift (h.enlarge hd g) = L.lift g :=
  M.lift_eq L (congrArg Subtype.val (h.adelic_enlarge hd g))

theorem enlarge_injective (hd : IsClosed (domain A.Z : Set B)) :
    Function.Injective (h.enlarge hd) := by
  intro f g he
  apply L.adelic_injective
  rw [← h.adelic_enlarge hd f, ← h.adelic_enlarge hd g, he]

theorem enlarge_trans (hd : IsClosed (domain A.Z : Set B)) (h' : Enlarges M N) (g : L.space) :
    h'.enlarge hd (h.enlarge hd g) = (h.trans h').enlarge hd g := by
  apply N.adelic_injective
  rw [adelic_enlarge, adelic_enlarge, adelic_enlarge]

end Enlarges
end Langlands.Stabilization.Ordinary.Spectral

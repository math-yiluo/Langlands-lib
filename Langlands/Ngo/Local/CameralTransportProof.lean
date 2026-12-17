import Langlands.Ngo.Local.CameralTransport
import Langlands.Ngo.Local.CentreEquivarianceProof
import Langlands.Ngo.Local.TameTransportProof
import Langlands.Ngo.Local.TameLeadingProof

/-! # Semilinear comparison on branch evaluations -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Representation Multiplicative

universe v v' u t t' r r'

section

variable {K K' : Type u} [Field K] [Field K']
    {L : Type r} {L' : Type r'} [Field L] [Field L']
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    [Algebra (LaurentSeries K') L'] [Algebra (PowerSeries K') L']
    [IsScalarTower (PowerSeries K') (LaurentSeries K') L'] [FiniteDimensional (LaurentSeries K') L']
    {c : Coordinates K L} {c' : Coordinates K' L'} {ζ : Kˣ} {ζ' : K'ˣ}
    {σ : L ≃ₐ[LaurentSeries K] L} {σ' : L' ≃ₐ[LaurentSeries K'] L'}

private theorem parameter_power (h : IsGenerator c ζ σ) (a : ℕ) :
    (σ ^ a) c.u = algebraMap (PowerSeries K) L (PowerSeries.C ((ζ : K) ^ a)) * c.u := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ' σ]
    change σ ((σ ^ a) c.u) = _
    rw [ih, map_mul, h.2.2.1, pow_succ, map_mul, map_mul, mul_assoc]
    exact congrArg (· * (algebraMap (PowerSeries K) L (PowerSeries.C (ζ : K)) * c.u))
      ((σ.restrictScalars (PowerSeries K)).commutes _)

theorem tame_semilinear_eigenvalue {k : K →+* K'} {H : L →+* L'} (hH : TameBaseCompatible k H)
    (hn : Module.finrank (LaurentSeries K) L = Module.finrank (LaurentSeries K') L')
    (h : IsGenerator c ζ σ) (h' : IsGenerator c' ζ' σ') {a : ℕ}
    (hc : ∀ z, H ((σ ^ a) z) = σ' (H z)) :
    ζ' = Units.map k.toMonoidHom ζ ^ a := by
  let t := Units.map H.toMonoidHom (tameParameter c)
  have ht : (tameOrder c' t).toAdd = 1 :=
    (congrArg toAdd (tameOrder_transport c c' hH hn _)).trans (tame_parameter_spec c).1
  have he : Units.map σ'.toMonoidHom t =
      tameConstant K' L' (Units.map k.toMonoidHom ζ ^ a) * t := by
    apply Units.ext
    change σ' (H c.u) = algebraMap (PowerSeries K') L'
      (PowerSeries.C ((Units.map k.toMonoidHom ζ ^ a : K'ˣ) : K')) * H c.u
    rw [← hc, parameter_power h, map_mul, Units.val_pow_eq_pow_val]
    have hbase := DFunLike.congr_fun hH (PowerSeries.C ((ζ : K) ^ a))
    rw [RingHom.comp_apply, RingHom.comp_apply, PowerSeries.map_C, map_pow] at hbase
    exact congrArg (· * H c.u) hbase.symm
  have hv := (tame_rotation h' t).2
  rw [he, map_mul, (tame_constant_spec c' _).2, ht, zpow_one] at hv
  exact (mul_right_cancel hv).symm

private theorem weyl_range {I : Type t} [Group I] {W : Type v} [Group W]
    {θ : I →* (L ≃ₐ[LaurentSeries K] L)} {π : I →* W} {g : I}
    (hπ : ∀ i j, θ i = θ j → π i = π j) (hg : IsGenerator c ζ (θ g)) :
    Subgroup.zpowers (π g) = π.range ∧ π g ^ Module.finrank (LaurentSeries K) L = 1 := by
  constructor
  · refine le_antisymm (Subgroup.zpowers_le.mpr ⟨g, rfl⟩) ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨a, ha⟩ := hg.2.1 (θ j)
    rw [hπ j (g ^ a) (by rw [map_pow, ha]), map_pow]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  · have hθ : θ (g ^ Module.finrank (LaurentSeries K) L) = θ 1 := by
      rw [map_pow, map_one, ← hg.1, pow_orderOf_eq_one]
    rw [← map_pow, hπ _ _ hθ, map_one]

end

set_option maxHeartbeats 600000 in
theorem cameralTransport : CameralTransportStatement.{v,v',u,t,t',r,r'} := by
  constructor
  · intro Γ _ I _ F M _ ρ C sC
    refine ⟨fun m => rfl, ?_, ?_⟩
    · intro F' h
      have he : (QuotientGroup.mk F : Γ ⧸ I) = QuotientGroup.mk F' :=
        QuotientGroup.eq.mpr h
      exact MulEquiv.ext fun x => congrArg
        (fun g => ofAdd (ρ.quotientToCoinvariants I g x.toAdd)) he.symm
    · intro s hs
      apply MulEquiv.ext
      intro x
      obtain ⟨m, hm⟩ := Coinvariants.mk_surjective (ρ.comp I.subtype) x.toAdd
      rw [← show ofAdd (Coinvariants.mk (ρ.comp I.subtype) m) = x from congrArg ofAdd hm]
      exact hs m
  intro K K' _ _ _ _ L L' _ _ _ _ _ _ _ _ _ _ D E I _ I' _ θ π θ' π' n
    hn hπ hπ' hgen hgen' k H hH b d hi hpair hQ j j' hj hj'
  obtain ⟨c, ζ, g, hζ, hg⟩ := hgen
  obtain ⟨c', ζ', g', hζ', hg'⟩ := hgen'
  obtain ⟨i, hiH, hib⟩ := hi g'
  obtain ⟨a, ha⟩ := hg.2.1 (θ i)
  have he : ζ' = Units.map k.toMonoidHom ζ ^ a :=
    tame_semilinear_eigenvalue hH hn hg hg' (a := a) (by rw [ha]; exact hiH)
  have hc : a.Coprime n := by
    have hroot : IsPrimitiveRoot ((Units.map k.toMonoidHom ζ : K'ˣ) : K') n :=
      hζ.map_of_injective k.injective
    apply (hroot.pow_iff_coprime Module.finrank_pos a).mp
    rw [← Units.val_pow_eq_pow_val, ← he]
    exact hζ'
  have hpow : characterRep D π i = characterRep D π g ^ a := by
    rw [← map_pow]
    change (π i).val.weightMap = (π (g ^ a)).val.weightMap
    rw [hπ i (g ^ a) (by rw [map_pow, ha])]
  rw [hpow] at hib
  obtain ⟨hsg, hng⟩ := weyl_range hπ hg
  obtain ⟨hsg', hng'⟩ := weyl_range hπ' hg'
  rw [← hn] at hng'
  have ht := hj' c' ζ' g' hζ' hg'
  rw [he] at ht
  have _ : NeZero n := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨B, Z, M, P, hB, hZ, hM, hjM, hzM, hP, _⟩ :=
    (centreEquivariance.{v,v',u,t,t',r} D π (π g) hsg ζ).2.2 E π' (π' g') hsg'
      k n a hng hng' hζ hc b d hib hpair hQ j j' (hj c ζ g hζ hg) ht
  refine ⟨B, Z, M, P, hB, hZ, hM, hjM, hzM, hP, ?_⟩
  intro p p' m m' hp hp' hpt
  obtain ⟨y, hy⟩ := Coinvariants.mk_surjective (cocharacterRep D π) m.toAdd
  rw [← hy, hM]
  have hζ'' : IsPrimitiveRoot (ζ' : K') (Module.finrank (LaurentSeries K') L') := hn ▸ hζ'
  apply (hp' c' ζ' g' hζ'' hg' (d y)).mpr
  have hval := (hp c ζ g hζ hg y).mp (congrArg ofAdd hy.symm)
  have hs : characterRep D π g ^ n = 1 := by
    rw [← map_pow]
    change (π (g ^ n)).val.weightMap = _
    rw [map_pow, hng]
    rfl
  have hu : ζ ^ n = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hζ.pow_eq_one]; rfl)
  have hy' : E.datum.flip.toPerfPair (d y) = (D.datum.flip.toPerfPair y).comp b :=
    LinearMap.ext fun x => hpair y x
  rw [he, hpt, hy']
  exact (tameTransport c c' k H hH hn).2.2 (characterRep D π g) (characterRep E π' g')
    b ζ a hs hu hc hib p (D.datum.flip.toPerfPair y) hval

end Langlands.Ngo.Local

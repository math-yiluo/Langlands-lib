import Langlands.Ngo.Local.TameCentreImage
import Langlands.Ngo.Local.CyclicCentreImageProof
import Langlands.Ngo.Local.TameTorusQuotientProof

/-! # Proof of the centre comparison for tame torus points -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Representation Multiplicative

universe u v t z r

variable {K : Type z} {L : Type r} [Field K] [Field L]
  [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
  [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
  [FiniteDimensional (LaurentSeries K) L] {c : Coordinates K L} {ζ : Kˣ}
  {σ : L ≃ₐ[LaurentSeries K] L}
  (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] {w : I →* D.datum.weylGroup}
  {s : D.datum.weylGroup}

local notation "degL" => Module.finrank (LaurentSeries K) L

variable (hζ : IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L)) (hσ : IsGenerator c ζ σ)
  (hs : Subgroup.zpowers s = w.range) (hn : s ^ Module.finrank (LaurentSeries K) L = 1)

include hζ hσ hs hn in
theorem existsUnique_tameQuotient : ∃! f, IsTameQuotient D s σ c ζ w f := by
  obtain ⟨g, hg⟩ : s ∈ w.range := hs ▸ Subgroup.mem_zpowers s
  apply tameQuotient c ζ σ hζ hσ s.val.weightMap (weyl_weightMap_pow_one D hn)
    (cocharacterRep D w) g D.datum.flip.toPerfPair
  · intro i
    have hm : w i ∈ Subgroup.zpowers s := by rw [hs]; exact ⟨i, rfl⟩
    have hfin : IsOfFinOrder s :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨degL, Module.finrank_pos, hn⟩
    obtain ⟨j, hj⟩ := hfin.mem_powers_iff_mem_zpowers.mpr hm
    refine ⟨j, ?_⟩
    rw [← map_pow]
    change ((w i)⁻¹).val.coweightEquiv.toLinearMap = ((w (g ^ j))⁻¹).val.coweightEquiv.toLinearMap
    change s ^ j = w i at hj
    rw [map_pow, hg, hj]
  · intro y x
    change D.datum.toLinearMap (s.val.weightEquiv x) (((w g)⁻¹).val.coweightEquiv y) =
      D.datum.toLinearMap x y
    rw [hg, s.val.toLinearMap_weightEquiv]
    change D.datum.toLinearMap x ((s⁻¹ * s).val.coweightEquiv y) = _
    rw [inv_mul_cancel]
    rfl

variable {f : tameTorus s.val.weightMap σ →* Multiplicative (cocharacterRep D w).Coinvariants}
  (hf : IsTameQuotient D s σ c ζ w f)

include hf in
theorem tameAuxiliary_natural
    {g : tameTorus (weylEquiv D s).val.weightMap σ →*
      Multiplicative (cocharacterRep (auxiliary D) (auxiliaryWeyl D w)).Coinvariants}
    (hg : IsTameQuotient (auxiliary D) (weylEquiv D s) σ c ζ (auxiliaryWeyl D w) g)
    (p : tameTorus s.val.weightMap σ) :
    g (tameAuxiliary D s σ p) = ofAdd (coinvariantMap D w (f p).toAdd) := by
  obtain ⟨y, hy⟩ := Coinvariants.mk_surjective (cocharacterRep D w) (f p).toAdd
  obtain ⟨hv, ha⟩ := (hf.2.2 p y).mp (congrArg ofAdd hy.symm)
  rw [← hy, coinvariantMap_mk]
  apply (hg.2.2 _ (embed D y)).mpr
  constructor
  · intro b
    change (tameOrder c (p.val (ofAdd (restrict D b)))).toAdd =
      D.datum.toLinearMap (restrict D (cyclicSum (weylEquiv D s).val.weightMap degL b)) y
    erw [restrict_cyclicSum]
    exact hv (restrict D b)
  · intro b hb
    change tameLeading c (p.val (ofAdd (restrict D b))) =
      ζ ^ D.datum.toLinearMap (restrict D (cyclicWeight (weylEquiv D s).val.weightMap degL b)) y
    erw [restrict_cyclicWeight]
    apply ha (restrict D b)
    erw [← restrict_cyclicSum]
    exact (congrArg (restrict D) hb).trans (map_zero _)

include hζ hs hn hf in
theorem tameCentre_represents (χ : Multiplicative (D.X ⧸ Q D) →* Kˣ) (y : D.Y) :
    f (tameCentre D s σ χ) = ofAdd (Coinvariants.mk (cocharacterRep D w) y) ↔
    Coinvariants.mk (cocharacterRep D w) y ∈ Submodule.torsion ℤ _ ∧
    ∀ x, Coinvariants.mk (characterRep D w) x ∈ Submodule.torsion ℤ _ →
      χ (ofAdd ((Q D).mkQ x)) = ζ ^ D.datum.toLinearMap (cyclicWeight s.val.weightMap degL x) y := by
  let _ : NeZero degL := ⟨Module.finrank_pos.ne'⟩
  rw [hf.2.2, cocharacter_torsion D hs hn hζ]
  simp_rw [character_torsion D hs hn]
  apply and_congr
  · apply forall_congr'
    intro x
    change (tameOrder c (tameConstant K L (χ (ofAdd ((Q D).mkQ x))))).toAdd =
      D.datum.toLinearMap (cyclicSum s.val.weightMap degL x) y ↔ _
    rw [(tame_constant_spec c _).1, toAdd_one, eq_comm]
  · apply forall_congr'
    intro x
    change (_ → tameLeading c (tameConstant K L (χ (ofAdd ((Q D).mkQ x)))) = _) ↔ _
    rw [(tame_constant_spec c _).2]
    rfl

include hζ hs hn hf in
theorem tameCentre_kernel (χ : Multiplicative (D.X ⧸ Q D) →* Kˣ) :
    f (tameCentre D s σ χ) = 1 ↔
      ∀ x, Coinvariants.mk (characterRep D w) x ∈ Submodule.torsion ℤ _ →
        χ (ofAdd ((Q D).mkQ x)) = 1 := by
  have h := tameCentre_represents D hζ hs hn hf χ 0
  simpa only [map_zero, ofAdd_zero, Submodule.zero_mem, true_and, zpow_zero] using h

variable [IsAlgClosed K]

include hζ hs hn hf in
theorem tameCentre_image (a : (cocharacterRep D w).Coinvariants) :
    coinvariantMap D w a = 0 ↔ ∃ χ, f (tameCentre D s σ χ) = ofAdd a := by
  let _ : NeZero degL := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨e, ⟨he, him⟩, _⟩ := (cyclicCentreImage D w s hs).2.2 degL hn ζ hζ
  let j := (Submodule.torsion ℤ (D.X ⧸ Q D)).subtype.toAddMonoidHom
  obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective (cocharacterRep D w) a
  rw [him]
  constructor
  · rintro ⟨hy, ψ, hψ⟩
    obtain ⟨χ, hχ⟩ := ((imageDual j).2.2 K ψ).mp (by
      intro b hb
      have eb : b = 0 := Subtype.ext hb
      rw [eb, ofAdd_zero, map_one])
    refine ⟨χ, (tameCentre_represents D hζ hs hn hf χ y).mpr ⟨hy, ?_⟩⟩
    intro x hx
    rw [← he y x hy hx, ← hψ, ← hχ]
    rfl
  · rintro ⟨χ, hχ⟩
    obtain ⟨hy, h⟩ := (tameCentre_represents D hζ hs hn hf χ y).mp hχ
    refine ⟨hy, χ.comp j.toMultiplicative, MonoidHom.ext fun b => ?_⟩
    change (χ.comp j.toMultiplicative).comp (restrictCentreTorsion D w).toMultiplicative
        (ofAdd b.toAdd) = e (ofAdd ⟨_, hy⟩) (ofAdd b.toAdd)
    generalize b.toAdd = d
    obtain ⟨d, hd⟩ := d
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (characterRep D w) d
    exact (h x hd).trans (he y x hy hd).symm

/-- Central constants and the auxiliary embedding in the tame quotient. -/
theorem tameCentreImage : TameCentreImageStatement.{u,v,t,z,r} := by
  intro K L _ _ _ _ _ _ _ c ζ σ hζ hσ D I _ w s hs hn
  have hn' : weylEquiv D s ^ Module.finrank (LaurentSeries K) L = 1 := by
    rw [← map_pow, hn, map_one]
  refine ⟨existsUnique_tameQuotient D hζ hσ hs hn,
    existsUnique_tameQuotient (auxiliary D) hζ hσ (auxiliary_weyl_generator D hs) hn', ?_⟩
  intro f hf
  exact ⟨tameCentre_image D hζ hs hn hf, tameCentre_kernel D hζ hs hn hf,
    fun _ hg => tameAuxiliary_natural D hf hg⟩

end Langlands.Ngo.Local

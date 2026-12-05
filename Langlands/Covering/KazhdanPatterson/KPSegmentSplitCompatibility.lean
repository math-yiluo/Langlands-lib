import Langlands.Covering.KazhdanPatterson.KPSegmentTwoBlockRefinement
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCoarseCompatibility

/-!
# Compatibility of the central character of `Z(Θ)` with a two-block split

Let `Θ = [a, b]_ρ` be a segment with an irreducible base, split as `[a, a + l₁ - 1]_ρ` and
`[a + l₁, b]_ρ`. The central character `ω` of a representation `Z(Θ)_ω` is genuine, and its value
at the lift of `a ^ n I` is the product of the scalars of the members of `Θ`; the same holds for
representations `Z([a, a + l₁ - 1]_ρ)` and `Z([a + l₁, b]_ρ)`. Hence `ω` is compatible with the
block tensor of these two representations on the two-block covered Levi of the split.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

/-- The central character `ω` of a representation `Z(Δ)_ω` of a segment with an irreducible
base is genuine: on the image of the coefficient group it is the faithful character `ε`. -/
theorem KPSegment.socle_character_inl
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
      (G Δ.degree) (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (hm : ∀ g, m.cochain g = 1) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (hσ : ∀ t v : Fin Δ.degree → Fˣ,
      G Δ.degree (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (Z : letI := (D Δ.degree).topology; GenuineSmoothRep.{u, u, u} (inl (G Δ.degree)) ε)
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z) (a : rootsOfUnity n F) :
    ω ⟨inl (G Δ.degree) a, (G Δ.degree).inl_mem_center a⟩ = ε.val a := by
  obtain ⟨m', τ, hτ, -⟩ := hZ
  have hirr (i : Fin Δ.shape.length) :
      letI := (D (Δ.shape.size i)).topology; (Δ.factors i).obj.IsIrreducible :=
    Δ.member_isIrreducible i hbase
  have ht := (isGenuineMetaplecticTensorProduct_iff_of_comparison Δ.shape n (G Δ.degree) hn
    (D Δ.degree) ε (fun i => K (Δ.shape.size i)) H c m' m hA (fun i => D (Δ.shape.size i))
    Δ.length_pos Δ.factors ω τ).mp hτ
  exact ((kpBlockTensor_compatible_iff_blockScalar Δ.shape m hm Δ.length_pos Δ.degree_pos
    Δ.factors hirr hskew hrad hσ ω).mp
    (centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn
      (D Δ.degree) ε (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
      Δ.length_pos Δ.factors hirr ω τ ht)).1 a

omit [NeZero n] in
/-- A two-block family of irreducible representations consists of irreducible
representations. -/
theorem blockPairFamily_isIrreducible {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (x : letI := (D a).topology; GenuineSmoothRep.{u, u, u} (inl (G a)) ε)
    (y : letI := (D b).topology; GenuineSmoothRep.{u, u, u} (inl (G b)) ε)
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible) :
    ∀ i : Fin (BlockShape.ofPair a b ha hb h).length,
      letI := (D ((BlockShape.ofPair a b ha hb h).size i)).topology;
      (blockPairFamily (T := fun s => letI := (D s).topology;
          GenuineSmoothRep.{u, u, u} (inl (G s)) ε) ha hb h x y i).obj.IsIrreducible := by
  intro i
  obtain ⟨i, hi⟩ := i
  change i < 2 at hi
  interval_cases i
  · exact hx
  · exact hy

omit [NeZero n] in
/-- The product of the block scalars of the members of `Θ` is the product of those of the
subsegments `[a, a + l₁ - 1]_ρ` and `[a + l₁, b]_ρ`. -/
theorem KPSegment.prod_kpBlockScalar_split
    (Θ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (l₁ l₂ : ℕ) (h₁ : 0 < l₁) (h₂ : 0 < l₂) (hl : l₁ + l₂ = Θ.length) (a : Fˣ) :
    ∏ i, kpBlockScalar Θ.shape Θ.factors a i =
      (∏ i, kpBlockScalar (Θ.reposition Θ.start l₁ h₁).shape
        (Θ.reposition Θ.start l₁ h₁).factors a i) *
      ∏ i, kpBlockScalar (Θ.reposition (Θ.start + l₁) l₂ h₂).shape
        (Θ.reposition (Θ.start + l₁) l₂ h₂).factors a i := by
  let g : ℕ → ℂ := fun k => kpScalarPowerValue (Θ.member k) a
  have e₀ : ∏ i, kpBlockScalar Θ.shape Θ.factors a i = ∏ i : Fin Θ.length, g i := rfl
  have e₁ : ∏ i, kpBlockScalar (Θ.reposition Θ.start l₁ h₁).shape
      (Θ.reposition Θ.start l₁ h₁).factors a i = ∏ i : Fin l₁, g i := rfl
  have e₂ : ∏ i, kpBlockScalar (Θ.reposition (Θ.start + l₁) l₂ h₂).shape
      (Θ.reposition (Θ.start + l₁) l₂ h₂).factors a i = ∏ i : Fin l₂, g (l₁ + i) :=
    Finset.prod_congr rfl fun i _ =>
      congrArg (fun X => kpScalarPowerValue X a) (Θ.reposition_shift_member l₁ l₂ h₂ i)
  rw [e₀, e₁, e₂, Fin.prod_univ_eq_prod_range g, Fin.prod_univ_eq_prod_range g,
    Fin.prod_univ_eq_prod_range (fun i => g (l₁ + i)), ← hl, Finset.prod_range_add]

/-- For a segment `Θ` with an irreducible base split into `[a, a + l₁ - 1]_ρ` and
`[a + l₁, b]_ρ`, the central character `ω` of a representation `Z(Θ)_ω` is compatible with the
block tensor of a `Z([a, a + l₁ - 1]_ρ)` and a `Z([a + l₁, b]_ρ)` on the covered Levi of the
two-block shape `(l₁ r₀, l₂ r₀)`, for a comparison with identity cochain. Every block shape of
positive rank is assumed to admit a comparison with identity cochain, `H` is skew with
radical the `n`th powers, and the covers restrict to the torus pairing on diagonal tori. -/
theorem KPSegment.split_compatible
    (Θ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (l₁ l₂ : ℕ) (h₁ : 0 < l₁) (h₂ : 0 < l₂) (hl : l₁ + l₂ = Θ.length)
    (hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hbase : letI := (D Θ.rank).topology; Θ.base.obj.IsIrreducible)
    (mB : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (Θ.splitShape l₁ l₂ h₁ h₂ hl)
        (fun i => K ((Θ.splitShape l₁ l₂ h₁ h₂ hl).size i)) H c)
      (G Θ.degree) (MonoidHom.id (rootsOfUnity n F))
      ((Θ.splitShape l₁ l₂ h₁ h₂ hl).leviEmbedding F))
    (hmB : ∀ g, mB.cochain g = 1)
    (ω : Subgroup.center (G Θ.degree).Extension →* ℂˣ)
    (Z : letI := (D Θ.degree).topology; GenuineSmoothRep.{u, u, u} (inl (G Θ.degree)) ε)
    (hZ : IsKPSegmentSocle hn hA K H c D ε Θ ω Z)
    (ω₁ : Subgroup.center (G (Θ.reposition Θ.start l₁ h₁).degree).Extension →* ℂˣ)
    (ω₂ : Subgroup.center (G (Θ.reposition (Θ.start + l₁) l₂ h₂).degree).Extension →* ℂˣ)
    (Z₁ : letI := (D (Θ.reposition Θ.start l₁ h₁).degree).topology;
      GenuineSmoothRep.{u, u, u} (inl (G (Θ.reposition Θ.start l₁ h₁).degree)) ε)
    (Z₂ : letI := (D (Θ.reposition (Θ.start + l₁) l₂ h₂).degree).topology;
      GenuineSmoothRep.{u, u, u} (inl (G (Θ.reposition (Θ.start + l₁) l₂ h₂).degree)) ε)
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε (Θ.reposition Θ.start l₁ h₁) ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε (Θ.reposition (Θ.start + l₁) l₂ h₂) ω₂ Z₂) :
    letI : TopologicalSpace (G Θ.degree).Extension := (D Θ.degree).topology
    CentralCharacterCompatible
      (coveredLeviAmbientCenter (Θ.splitShape l₁ l₂ h₁ h₂ hl) (G Θ.degree))
      (coveredLeviPowerSubgroup (Θ.splitShape l₁ l₂ h₁ h₂ hl) n (G Θ.degree))
      (coveredLeviCenterCharacter (Θ.splitShape l₁ l₂ h₁ h₂ hl) (G Θ.degree) ω)
      (coveredLeviBlockPowerTensor (Θ.splitShape l₁ l₂ h₁ h₂ hl) n (G Θ.degree) hn
        (D Θ.degree) ε (fun i => K ((Θ.splitShape l₁ l₂ h₁ h₂ hl).size i)) H c mB hA
        (fun i => D ((Θ.splitShape l₁ l₂ h₁ h₂ hl).size i)) Nat.zero_lt_two
        (blockPairFamily (T := fun s => letI := (D s).topology;
            GenuineSmoothRep.{u, u, u} (inl (G s)) ε)
          (Θ.reposition Θ.start l₁ h₁).degree_pos
          (Θ.reposition (Θ.start + l₁) l₂ h₂).degree_pos
          (Θ.split_degree_add l₁ l₂ hl) Z₁ Z₂)).obj.representation := by
  have e := hcmp (s := Θ.degree) Θ.degree_pos Θ.shape
  have e₁ := hcmp (s := (Θ.reposition Θ.start l₁ h₁).degree)
    (Θ.reposition Θ.start l₁ h₁).degree_pos (Θ.reposition Θ.start l₁ h₁).shape
  have e₂ := hcmp (s := (Θ.reposition (Θ.start + l₁) l₂ h₂).degree)
    (Θ.reposition (Θ.start + l₁) l₂ h₂).degree_pos (Θ.reposition (Θ.start + l₁) l₂ h₂).shape
  have hirr₁ : letI := (D (Θ.reposition Θ.start l₁ h₁).degree).topology; Z₁.obj.IsIrreducible :=
    by obtain ⟨_, _, _, h⟩ := hZ₁; exact h.1
  have hirr₂ : letI := (D (Θ.reposition (Θ.start + l₁) l₂ h₂).degree).topology;
      Z₂.obj.IsIrreducible := by
    obtain ⟨_, _, _, h⟩ := hZ₂; exact h.1
  have hirr := blockPairFamily_isIrreducible (Θ.reposition Θ.start l₁ h₁).degree_pos
    (Θ.reposition (Θ.start + l₁) l₂ h₂).degree_pos (Θ.split_degree_add l₁ l₂ hl) Z₁ Z₂ hirr₁ hirr₂
  refine (kpBlockTensor_compatible_iff_blockScalar (Θ.splitShape l₁ l₂ h₁ h₂ hl) mB hmB
    Nat.zero_lt_two Θ.degree_pos _ hirr hskew hrad (htorus _) ω).mpr
    ⟨Θ.socle_character_inl hbase e.choose e.choose_spec hskew hrad (htorus _) ω Z hZ, fun a => ?_⟩
  have hprod : ∏ i, kpBlockScalar (Θ.splitShape l₁ l₂ h₁ h₂ hl)
      (blockPairFamily (T := fun s => letI := (D s).topology;
            GenuineSmoothRep.{u, u, u} (inl (G s)) ε)
          (Θ.reposition Θ.start l₁ h₁).degree_pos
          (Θ.reposition (Θ.start + l₁) l₂ h₂).degree_pos
          (Θ.split_degree_add l₁ l₂ hl) Z₁ Z₂) a i =
      kpScalarPowerValue Z₁ a * kpScalarPowerValue Z₂ a :=
    Fin.prod_univ_two _
  rw [hprod, (Θ.reposition Θ.start l₁ h₁).kpScalarPowerValue_of_socle hbase e₁.choose
      e₁.choose_spec hskew hrad (htorus _) ω₁ Z₁ hZ₁ a,
    (Θ.reposition (Θ.start + l₁) l₂ h₂).kpScalarPowerValue_of_socle hbase e₂.choose
      e₂.choose_spec hskew hrad (htorus _) ω₂ Z₂ hZ₂ a,
    ← Θ.prod_kpBlockScalar_split l₁ l₂ h₁ h₂ hl a]
  exact Θ.character_eq_prod_kpBlockScalar hbase e.choose hZ.choose e.choose_spec hskew hrad
    (htorus _) ω hZ.choose_spec.choose hZ.choose_spec.choose_spec.1 a

end Langlands.KazhdanPatterson

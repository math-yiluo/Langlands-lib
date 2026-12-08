import Langlands.Covering.KazhdanPatterson.KPProductExchangeMirror
import Langlands.Representation.Classification.ArtinianSocleEmbedding
import Langlands.Representation.Classification.MultiplicityOneConstituentProof
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle

/-! # Socle transfer through three-block products -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open CategoryTheory

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

/-- An induced product with the two ordered factors `X` and `Y` at the character `ω`. -/
abbrev IsKPPairProduct {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (X : 𝓡 a) (Y : 𝓡 b) (ω : Subgroup.center (𝒢 N).Extension →* ℂˣ) (P : 𝓡 N) : Prop :=
  IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
    (blockPairFamily (T := fun s => 𝓡 s) ha hb h X Y) ω P

omit [NeZero n] in
/-- A product with Jacquet multiplicity one has any supplied irreducible subrepresentation
as its irreducible socle, with uniqueness of the image of the embedding. -/
theorem IsKPInducedProduct.isIrreducibleSocle_of_jacquetMultiplicityOne
    {N : ℕ} {B : BlockShape N} {hB : 0 < B.length} {π : ∀ i : Fin B.length, 𝓡 (B.size i)}
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P W : 𝓡 N}
    (hP : IsKPInducedProduct hn hA K H c D ε B hB π ω P)
    (hmult : IsKPProductJacquetMultiplicityOne hn hA K H c D ε B hB π ω)
    (hW : letI := (D N).topology; W.obj.IsIrreducible)
    (hWP : letI := (D N).topology; W.obj.IsSubrepresentation P.obj) :
    letI := (D N).topology
    Classification.IsIrreducibleSocle P.obj.representation W.obj.representation := by
  let := (D N).topology
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
  obtain ⟨S, hS, ⟨j, hj⟩, hSi, hSm⟩ :=
    kpNormalizedInduction_socle_of_jacquetMultiplicityOne (𝒢 N) (D N) hn ε B τ hτ.1 (hmult m τ hτ)
  let Fn : SmoothRep.{0, u, u} ℂ (𝒢 N).Extension ⥤ Rep.{u} ℂ (𝒢 N).Extension := SmoothRep.toRep
  let : Fn.Additive := ⟨fun {_ _} {_ _} => rfl⟩
  obtain ⟨_, _, _, _, _, _, _, huniq⟩ :=
    Classification.multiplicityOneSocleCore Fn
      ((kpNormalizedInduction (𝒢 N) (D N) hn ε B).obj τ).obj S.obj hSm ⟨S, hS, j, hj⟩
      (fun E hE i hi => by
        obtain ⟨f⟩ := hSi E hE ⟨i, hi⟩
        exact ⟨1, (irreducibleMultiplicity.2 ℂ _ E.obj S.obj hE 1).mpr
          (Or.inl ⟨⟨SmoothRep.equivOfIso f⟩, rfl⟩), Nat.one_pos⟩)
  have hsoc : Classification.IsIrreducibleSocle
      ((kpNormalizedInduction (𝒢 N) (D N) hn ε B).obj τ).obj.representation S.representation :=
    ⟨hS, SmoothRep.hom j, hj, fun V _ _ ρ hρ f hf =>
      (huniq V ρ hρ f hf).trans (huniq S S.representation hS (SmoothRep.hom j) hj).symm⟩
  let e' := (ObjectProperty.ι _).mapIso e
  obtain ⟨f⟩ := hSi W.obj hW (hWP.trans_iso e'.symm)
  exact (hsoc.of_equiv (SmoothRep.equivOfIso e')).of_targetEquiv (SmoothRep.equivOfIso f.symm)

omit [NeZero n] in
/-- A nonzero subproduct of an induced representation with irreducible socle has the
same irreducible socle. -/
theorem IsKPInducedProduct.isIrreducibleSocle_of_isSubrepresentation
    {N : ℕ} {B : BlockShape N} {hB : 0 < B.length} {π : ∀ i : Fin B.length, 𝓡 (B.size i)}
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P Q W : 𝓡 N}
    (hP : IsKPInducedProduct hn hA K H c D ε B hB π ω P) (hN : 0 < N)
    (hPQ : letI := (D N).topology; P.obj.IsSubrepresentation Q.obj)
    (hQ : letI := (D N).topology
      Classification.IsIrreducibleSocle Q.obj.representation W.obj.representation) :
    letI := (D N).topology
    Classification.IsIrreducibleSocle P.obj.representation W.obj.representation := by
  let := (D N).topology
  let : Nontrivial P.obj := hP.nontrivial hN
  obtain ⟨f, hf⟩ := hPQ
  let g := SmoothRep.hom f
  obtain ⟨j, hj⟩ := hQ.finiteLengthSubobjectEmbedding hP.hasFiniteLength g hf
  obtain ⟨hi, i, hi', huniq⟩ := hQ
  refine ⟨hi, j, hj, fun V _ _ ρ hρ k hk => ?_⟩
  apply Submodule.map_injective_of_injective (f := g.toLinearMap) hf
  have he := (huniq V ρ hρ (g.comp k) (hf.comp hk)).trans
    (huniq _ _ hi (g.comp j) (hf.comp hj)).symm
  exact (LinearMap.range_comp _ _).symm.trans (he.trans (LinearMap.range_comp _ _))

set_option maxHeartbeats 1000000 in
/-- Let `V` embed in `X × Z` and `U` embed in `Y × Z`, for irreducible representations
`X, Y, Z, V, U`. Suppose `X × Y` is irreducible and commutes, `X × U` is irreducible,
and `X × Y × Z` has Jacquet multiplicity one. Then `X × U` is the irreducible socle of
`Y × V`, at any common inducing character. -/
theorem KPProductCalculus.isIrreducibleSocle_of_pairEmbeddings
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {N a b d s v u' : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hs : a + b = s) (hv : a + d = v) (hu : b + d = u')
    (hPdeg : b + v = N) (hWdeg : a + u' = N)
    {X : 𝓡 a} {Y : 𝓡 b} {Z : 𝓡 d} {C : 𝓡 s} {V IV : 𝓡 v} {U IU : 𝓡 u'}
    (hX : letI := (D a).topology; X.obj.IsIrreducible)
    (hY : letI := (D b).topology; Y.obj.IsIrreducible)
    (hZ : letI := (D d).topology; Z.obj.IsIrreducible)
    (hV : letI := (D v).topology; V.obj.IsIrreducible)
    (hU : letI := (D u').topology; U.obj.IsIrreducible)
    {ωC : Subgroup.center (𝒢 s).Extension →* ℂˣ}
    (hC : IsKPCommutingProduct hn hA K H c D ε ha hb hs (by omega) X Y ωC C)
    {ωV : Subgroup.center (𝒢 v).Extension →* ℂˣ}
    (hIV : IsKPPairProduct (hn := hn) (hA := hA) ha hd hv X Z ωV IV)
    (hVIV : letI := (D v).topology; V.obj.IsSubrepresentation IV.obj)
    {ωU : Subgroup.center (𝒢 u').Extension →* ℂˣ}
    (hIU : IsKPPairProduct (hn := hn) (hA := hA) hb hd hu Y Z ωU IU)
    (hUIU : letI := (D u').topology; U.obj.IsSubrepresentation IU.obj)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P W : 𝓡 N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) hb (by omega) hPdeg Y V ω P)
    (hW : IsKPPairProduct (hn := hn) (hA := hA) ha (by omega) hWdeg X U ω W)
    (hWi : letI := (D N).topology; W.obj.IsIrreducible)
    (hmult : IsKPProductJacquetMultiplicityOne hn hA K H c D ε
      (BlockShape.ofTriple a b d ha hb hd (by omega)) (Nat.succ_pos 2)
      (blockTripleFamily (T := fun r => 𝓡 r) ha hb hd (by omega) X Y Z) ω) :
    letI := (D N).topology
    Classification.IsIrreducibleSocle P.obj.representation W.obj.representation := by
  have hs0 : 0 < s := by omega
  have hv0 : 0 < v := by omega
  have hsN : s + d = N := by omega
  obtain ⟨ωX, hX₁⟩ := hcalc.exists_oneBlock_self ha hX
  obtain ⟨ωY, hY₁⟩ := hcalc.exists_oneBlock_self hb hY
  obtain ⟨ωZ, hZ₁⟩ := hcalc.exists_oneBlock_self hd hZ
  have hC₁ := hC.2.1
  have hC₂ := hC.2.2
  have hCi := hC.1
  obtain ⟨hgen, hscalar⟩ := hcalc.pair_scalar hb hv0 hPdeg hY hV hP
  have hVs : ∀ z, kpScalarPowerValue V z = kpScalarPowerValue X z * kpScalarPowerValue Z z :=
    fun z => (IsKPInducedProduct.kpScalarPowerValue_of_isSubrepresentation hIV hV hVIV z).trans
      ((hcalc.pair_scalar ha hd hv hX hZ hIV).2 z)
  have hCs : ∀ z, kpScalarPowerValue C z = kpScalarPowerValue X z * kpScalarPowerValue Y z :=
    fun z => (hC₁.kpScalarPowerValue_of_isSubrepresentation hCi
      (SmoothRep.isSubrepresentation_self _) z).trans ((hcalc.pair_scalar ha hb hs hX hY hC₁).2 z)
  obtain ⟨Q, hQ⟩ := hcalc.exists_triple ha hb hd (by omega) hX hY hZ hgen
    fun z => by rw [hscalar, hVs]; ring
  obtain ⟨Q', hQ'⟩ := hcalc.exists_triple hb ha hd (by omega) hY hX hZ hgen
    fun z => by rw [hscalar, hVs]; ring
  obtain ⟨R, hR⟩ := hcalc.exists_pair hs0 hd hsN hCi hZ hgen
    fun z => by rw [hscalar, hVs, hCs]; ring
  obtain ⟨e⟩ := (hcalc.assoc.leftTriple ha hb hd hs hsN hX hY hZ hCi hC₁ hZ₁ hR hQ).2.2
    ⟨Iso.refl C⟩
  obtain ⟨e'⟩ := (hcalc.assoc.leftTriple hb ha hd (by omega) hsN hY hX hZ hCi hC₂ hZ₁ hR hQ').2.2
    ⟨Iso.refl C⟩
  have hPQ' := (hcalc.assoc.rightTriple hb ha hd hv hPdeg hY hX hZ hV hY₁ hIV hP hQ').1 hVIV
  have hWQ := (hcalc.assoc.rightTriple ha hb hd hu hWdeg hX hY hZ hU hX₁ hIU hW hQ).1 hUIU
  let := (D N).topology
  have hPQ : P.obj.IsSubrepresentation Q.obj := hPQ'.trans_iso ((ObjectProperty.ι _).mapIso (e'.symm ≪≫ e))
  exact IsKPInducedProduct.isIrreducibleSocle_of_isSubrepresentation hP (by omega) hPQ
    (hQ.isIrreducibleSocle_of_jacquetMultiplicityOne hmult hWi hWQ)

end Langlands.KazhdanPatterson

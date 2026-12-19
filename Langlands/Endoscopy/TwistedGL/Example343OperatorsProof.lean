import Langlands.Endoscopy.TwistedGL.Example343OperatorsStatement
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentDiagramProof
import Langlands.Representation.NormalizedIntertwining.SegmentDiagramImage
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImageProof
import Langlands.Representation.NormalizedIntertwining.GenericSegmentImageHead
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalValue
import Langlands.Representation.Classification.RankOneSegmentCharacter
import Langlands.Representation.Classification.SegmentSocleDecreasingHead
import Langlands.Representation.RankinSelberg.HighlyRamified.PairInductionGenericity
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.Classification.SquareIntegrableUnitarityProof
import Langlands.Representation.NormalizedIntertwining.DiscretePairLinkage
import Langlands.Representation.Classification.OrderedMultisegmentHeadReduction
import Langlands.Representation.Classification.SingletonSegmentSocle
import Langlands.Representation.Tensor.SmoothSubquotients
import Langlands.Representation.Tensor.ExternalSubquotient

/-! # Normalized operators for the strings of lengths three and one -/

noncomputable section
namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear NormalizedIntertwining HarmonicAnalysis Classification _root_.CategoryTheory

universe u v

namespace Example343

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

local instance : TopologicalSpace F.Carrier := (T).topology
local instance : ValuativeRel F.Carrier := (T).valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := (T).localField

private abbrev line (r : ℕ) : SmoothRep.{0,u,max u v} ℂ (GeneralLinear r F.Carrier) :=
  SmoothRep.of (Representation.trivial ℂ (GeneralLinear r F.Carrier) (ULift.{max u v} ℂ))
    (fun _ => ⟨⊤, fun _ => rfl⟩)

private theorem line_irreducible (r : ℕ) : (line.{u,v} F r).representation.IsIrreducible :=
  (line.{u,v} F r).representation.isIrreducible_of_complex_finrank_eq_one
    (ULift.moduleEquiv.finrank_eq.trans (Module.finrank_self ℂ))

private theorem line_properties :
    (line.{u,v} F 1).representation.IsIrreducible ∧ (line.{u,v} F 1).IsAdmissible ∧
    IsUnitarizable (line.{u,v} F 1).representation ∧
    (T).IsSquareIntegrable (line.{u,v} F 1).representation := by
  let E : (Representation.trivial ℂ (GeneralLinear 1 F.Carrier) ℂ).Equiv
      (line.{u,v} F 1).representation := Representation.Equiv.mk ULift.moduleEquiv.symm (fun _ => rfl)
  have hs := (JacquetLanglands.isSquareIntegrable_iff_of_equiv E).mp
    (JacquetLanglands.isSquareIntegrable_trivial_one F.Carrier)
  have hi := line_irreducible.{u,v} F 1
  exact ⟨hi, hs.isAdmissible, glSquareIntegrableUnitarity p F T 1 Nat.one_pos
    (line F 1) (line F 1).representation hi hs, hs⟩

private abbrev C := BlockShape.singletons 4
private abbrev blocks : Blocks.{u,max u v} T C := trivialBlocks.{u,v} F C

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)

private theorem regular (r : Equiv.Perm (Fin 4)) (s : Fin 4 → ℂ)
    (h : ∀ ij ∈ permutationInversions 4 r, -1 < (s ij.1 - s ij.2).re) :
    IsNormalizedHolomorphicAt.{u,v} F ψ ν (B := C) r (blocks F) s :=
  normalizedHolomorphic_of_neg_one_lt normalizedCocycle temperedHolomorphy ψ ν (blocks F)
    (fun _ => line_properties F) r s h

set_option maxHeartbeats 1800000

private theorem bijective (r : Equiv.Perm (Fin 4)) (s : Fin 4 → ℂ)
    (h : ∀ ij ∈ permutationInversions 4 r, |(s ij.1 - s ij.2).re| < 1) :
    NormalizedBijection.{u,v} F ψ ν r (blocks F) s := by
  have hh := regular.{u,v} F ψ ν r s (fun ij hij => (abs_lt.mp (h ij hij)).1)
  obtain ⟨A,hA⟩ := exists_valueAt hh
  refine ⟨A, hA, ?_⟩
  exact normalizedValue_bijective_of_abs_lt_one.{u,v} normalizedCocycle temperedHolomorphy
    ψ ν (B := C) (blocks F) (fun _ => line_properties.{u,v} F) r s h A hA

private theorem top_bijection : NormalizedBijection.{u,v} F ψ ν (Equiv.swap 1 2) (blocks F)
    ![1, 0, 0, -1] := by
  apply bijective
  intro ij hij
  have : ij = (1, 2) := (by decide : ∀ ab ∈ permutationInversions 4 (Equiv.swap 1 2),
    ab = (1, 2)) ij hij
  subst ij
  norm_num

private abbrev initial (x : ℝ) : SupercuspidalRep.{u,max u v} (F := F.Carrier) (n := 1) :=
  let A : SupercuspidalRep.{u,max u v} (F := F.Carrier) (n := 1) :=
    ⟨line F 1, (line_properties F).1, RankinSelberg.HighlyRamified.isSupercuspidal_rankOne
      (line_properties F).2.1⟩
  A.twist ((T).determinantPowerCharacter 1 x) ((T).isOpen_ker_determinantPowerCharacter 1 x)
    ((T).ker_determinant_le_ker_determinantPowerCharacter 1 x)

private theorem trivialEquiv {G : Type u} {V : Type v} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hi : ρ.IsIrreducible) (h : ∀ g x, ρ g x = x) :
    Nonempty (ρ.Equiv (Representation.trivial ℂ G (ULift.{max u v} ℂ))) := by
  let := hi
  let := CuspidalSupport.nontrivial_of_isIrreducible ρ (hρ := hi)
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  let τ := Representation.trivial ℂ G ℂ
  let := τ.isIrreducible_of_complex_finrank_eq_one (Module.finrank_self ℂ)
  let f : τ.IntertwiningMap ρ :=
    { toLinearMap := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight x
      isIntertwining' g := LinearMap.ext fun a => (h g (a • x)).symm }
  have hf : f ≠ 0 := by
    intro he
    have he' := DFunLike.congr_fun he (1 : ℂ)
    change (1 : ℂ) • x = 0 at he'
    exact hx (by simpa using he')
  exact ⟨(f.ofBijective ⟨(Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf,
    (Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right hf⟩).symm.trans
      (Representation.Equiv.mk ULift.moduleEquiv.symm (fun _ => rfl))⟩

private theorem descending (k : ℕ) :
    (T).twistedProductInduced (BlockShape.uniform (k+1) 1 Nat.one_pos)
      (fun _ => line.{u,v} F 1) (fun j => (k : ℝ) / 2 - (j : ℕ)) =
    (T).segmentInducedDown (initial.{u,v} F (-((k : ℝ) / 2))).obj (k+1) Nat.one_pos := by
  unfold PadicField.TopologicalData.twistedProductInduced PadicField.TopologicalData.segmentInducedDown
  congr 1
  funext i
  have hi : (i : ℕ) ≤ k := Nat.le_of_lt_succ i.isLt
  have ha : ((k+1-1-(i : ℕ) : ℕ) : ℝ) + -((k : ℝ) / 2) = (k : ℝ) / 2 - (i : ℕ) := by
    rw [Nat.add_sub_cancel, Nat.cast_sub hi]
    ring
  have he : twist ((T).determinantPowerCharacter 1 ((k+1-1-(i : ℕ) : ℕ) : ℝ))
      (twist ((T).determinantPowerCharacter 1 (-((k : ℝ) / 2))) (line.{u,v} F 1).representation) =
      twist ((T).determinantPowerCharacter 1 ((k : ℝ) / 2 - (i : ℕ))) (line.{u,v} F 1).representation := by
    rw [twist_twist, PadicField.TopologicalData.determinantPowerCharacter,
      ← realPowerCharacter_add, ha]
  have aux {r r' : Representation ℂ (GeneralLinear 1 F.Carrier) (ULift.{max u v} ℂ)}
      (e : r = r') (h : IsSmooth r) (h' : IsSmooth r') : SmoothRep.of r h = SmoothRep.of r' h' := by
    cases e
    rfl
  apply aux he.symm

private theorem row_image (k : ℕ) :
    ∃ A, IsNormalizedValue.{u,v} F ψ ν (B := BlockShape.uniform (k+1) 1 Nat.one_pos)
        Fin.revPerm (fun _ => line F 1) (fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      Nonempty (A.range.toRepresentation.Equiv (line.{u,v} F ((k+1)*1)).representation) := by
  have h := line_properties.{u,v} F
  obtain ⟨J, ⟨A, hA, ⟨e⟩⟩, hJ⟩ := exists_centeredSegmentHead.{u,v} langlandsQuotientImage ψ ν
    Nat.one_pos k (line F 1) ⟨h.1, h.2.2⟩
  let D := initial.{u,v} F (-((k : ℝ) / 2))
  let Δ : (T).Segment.{max u v,u} := ⟨⟨1, Nat.one_pos, D.isoClass⟩, k+1, k.succ_pos⟩
  obtain ⟨π, hπ, hhead⟩ := segmentZelevinskyConstituentExistence F T Δ
  rw [descending] at hJ
  obtain ⟨hi,q,hq,_⟩ := hJ
  obtain ⟨eJ⟩ := (hhead D rfl).nonempty_equiv_of_quotient hi q hq
  let χ := realPowerCharacter (T).normalizedAbsUnits (-((k : ℝ) / 2))
  have hχ : HasScalarCharacter D.obj.representation (MonoidHom.id _) (χ.comp determinant) :=
    fun _ _ => rfl
  obtain ⟨D', hD', hπi, j, hj, _⟩ := hπ
  have hs := segmentRankOneZelevinskyCharacter.{u,max u v} F T Δ χ D rfl rfl hχ π
    ⟨D', hD', hπi, j, hj⟩
  have hc : (T).determinantPowerCharacter Δ.degree (((Δ.length : ℝ)-1)/2) *
      χ.comp (determinant : GeneralLinear Δ.degree F.Carrier →* F.Carrierˣ) = 1 := by
    change realPowerCharacter ((T).determinantNorm Δ.degree) ((((k+1 : ℕ) : ℝ)-1)/2) *
      realPowerCharacter ((T).determinantNorm Δ.degree) (-((k : ℝ) / 2)) = 1
    rw [← realPowerCharacter_add, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      add_neg_cancel, realPowerCharacter_zero]
  have ht (g) (x) : π.representation g x = x := by
    have hh := hs g x
    rw [hc] at hh
    simpa using hh
  obtain ⟨et⟩ := trivialEquiv.{u,max u v} π.representation hπi ht
  exact ⟨A, hA, ⟨e.trans (eJ.trans et)⟩⟩

private theorem factor {G X Y Z : Type*} [Group G] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    {ρ : Representation ℂ G X} {τ : Representation ℂ G Y} {υ : Representation ℂ G Z}
    (A : ρ.IntertwiningMap τ) (E : υ.IntertwiningMap τ) (hi : Function.Injective E)
    (ha : ∀ x, ∃ z, E z = A x) (he : ∀ z, ∃ x, E z = A x) :
    ∃ q : ρ.IntertwiningMap υ, Function.Surjective q ∧ E.comp q = A := by
  choose f hf using ha
  let q : ρ.IntertwiningMap υ :=
    { toLinearMap :=
        { toFun := f
          map_add' x y := hi (by rw [map_add, hf, hf, hf, map_add])
          map_smul' c x := hi (by simp only [RingHom.id_apply, map_smul, hf]) }
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        change f (ρ g x) = υ g (f x)
        apply hi
        rw [hf, E.isIntertwining, hf, A.isIntertwining] }
  refine ⟨q, fun z => ?_, Representation.IntertwiningMap.ext (LinearMap.ext hf)⟩
  obtain ⟨x,hx⟩ := he z
  exact ⟨x, hi ((hf x).trans hx.symm)⟩

private theorem quotient_of_value {N : ℕ} {D B : BlockShape N}
    {δ : Blocks.{u,max u v} T D} {J : Blocks.{u,max u v} T B}
    {a b : Equiv.Perm (Fin D.length)} {s : Fin D.length → ℂ}
    (hd : ∀ i, (δ i).representation.IsIrreducible ∧ (δ i).IsAdmissible)
    (h₁ : IsNormalizedHolomorphicAt.{u,v} F ψ ν b δ s)
    (h₂ : IsNormalizedHolomorphicAt.{u,v} F ψ ν (B := permutedShape D b) a
      (permutedBlocks b δ) (permutedParameter b s))
    (h₃ : IsNormalizedHolomorphicAt.{u,v} F ψ ν (a * b) δ s)
    (h : ∀ A, IsNormalizedValue.{u,v} F ψ ν (a * b) δ s A →
      ∃ (q : InducedMap T D δ s J 0)
        (j : InducedMap T B J 0 (permutedBlocks (a * b) δ) (permutedParameter (a * b) s)),
        Function.Surjective q ∧ Function.Injective j ∧ j.comp q = A) :
    NormalizedQuotient.{u,v} F ψ ν b a δ J s := by
  obtain ⟨X,hX⟩ := h₁.exists_value
  obtain ⟨Y,hY⟩ := h₂.exists_value
  obtain ⟨A,hA⟩ := h₃.exists_value
  obtain ⟨q,j,hq,hj,hc⟩ := h A hA
  exact ⟨X,Y,hX,hY,q,j,hq,hj,hc.trans (normalizedValue_comp normalizedCocycle hd hX hY hA)⟩

set_option maxHeartbeats 14000000 in
private theorem rows {m : ℕ} (n k : Fin m → ℕ)
    (π : ∀ i, SmoothRep.{0,u,max u v} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ IsUnitarizable (π i).representation ∧
      (T).IsSquareIntegrable (π i).representation)
    (J : Blocks.{u,max u v} T (segmentBlockShape n k))
    (hJ : ∀ i, ∃ A, IsNormalizedValue.{u,v} F ψ ν
      (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
      Fin.revPerm (fun _ => π i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      Nonempty (A.range.toRepresentation.Equiv (J i).representation))
    (b : Equiv.Perm (Fin (∑ i, (k i + 1)))) :
    let S := segmentShape n k
    let D := permutedShape S b⁻¹
    let δ := permutedBlocks (B := S) b⁻¹ (segmentBlocks T (n := n) k π)
    let s := permutedParameter (B := S) b⁻¹ (segmentParameter k 0)
    (∀ i j : Fin D.length, i < j → -1 < (s i - s j).re) →
    IsNormalizedHolomorphicAt.{u,v} F ψ ν (B := permutedShape D b) (segmentReversal k)
      (permutedBlocks b δ) (permutedParameter b s) →
    NormalizedQuotient.{u,v} F ψ ν b (segmentReversal k) δ J s := by
  intro S D δ s ha h₂
  have hd (i : Fin D.length) : (δ i).representation.IsIrreducible ∧ (δ i).IsAdmissible ∧
      IsUnitarizable (δ i).representation ∧ (T).IsSquareIntegrable (δ i).representation := by
    have hi := hπ ((segmentPosition k).symm (b i)).1
    exact ⟨hi.1, hi.2.2.isAdmissible, hi.2⟩
  have h₁ (r : Equiv.Perm (Fin D.length)) :=
    normalizedHolomorphic_of_neg_one_lt.{u,v} normalizedCocycle temperedHolomorphy
      ψ ν δ hd r s (fun ij hij => ha _ _ ((mem_permutationInversions_iff _ _ _).mp hij).1)
  refine quotient_of_value F ψ ν (fun i => ⟨(hd i).1, (hd i).2.1⟩) (h₁ b) h₂ (h₁ _) ?_
  rintro A₃ ⟨R,hR,hr,rfl⟩
  let lam := fun t => permutedParameter (B := S) b⁻¹ (segmentParameter k t)
  let c (i : Fin S.length) : ℂ :=
    let x := (segmentPosition k).symm (b i)
    (((k x.1 : ℝ) / 2 - (x.2 : ℕ) : ℝ) : ℂ)
  let e (i : Fin S.length) (j : Fin m) : ℤ := if ((segmentPosition k).symm (b i)).1 = j then 1 else 0
  have haff (t : Fin m → ℂ) : lam t = fun i => c i + ∑ j, (e i j : ℂ) * t j := by
    funext i
    let l := ((segmentPosition k).symm (b i)).1
    change c i + t l = c i + ∑ j, (e i j : ℂ) * t j
    simp [e, l]
  have hres := isValueAt_restricted_of_isRegularAt hR lam c e haff (s := 0) hr
  have hD := squareIntegrableSegmentDiagram.{u,v} p F ψ ν m n k π hπ J hJ 1 b 0
  have hb (i : Fin m) (a d : Fin (k i + 1)) (h : a < d) :
      segmentPosition k ⟨i,a⟩ < segmentPosition k ⟨i,d⟩ := by
    simp only [segmentPosition, BlockShape.finSigmaFinEquiv_lt_iff]
    exact Or.inr ⟨trivial,h⟩
  obtain ⟨E,_,hi,_,_,_,_,_,_,_,hN,hs⟩ := hD ha hb (by simp)
  obtain ⟨A,hA⟩ := exists_valueAt hN
  obtain ⟨hleft,hright,_⟩ := hs _ A hres hA
  have hl (x) : ∃ z, E 0 z = R.value s x := by
    obtain ⟨z,hz⟩ := hleft x
    exact ⟨z, inducedEval_ext hz⟩
  have ht (z) : ∃ x, E 0 z = R.value s x := by
    obtain ⟨x,hx⟩ := hright z
    exact ⟨x, inducedEval_ext hx⟩
  obtain ⟨q,hsur,hq'⟩ := factor (R.value s) (E 0) (hi 0) hl ht
  exact ⟨q,E 0,hsur,hi 0,hq'⟩

private abbrev lengths : Fin 2 → ℕ := ![2,0]
private abbrev a4 := Equiv.swap (0 : Fin 4) 2
private abbrev b4 := Equiv.swap (2 : Fin 4) 3
private abbrev start : Fin 4 → ℂ := ![1,0,0,-1]

private abbrev middle : Fin 4 → ℂ := ![1,0,-1,0]

private theorem reversal : (segmentReversal lengths : Equiv.Perm (Fin 4)) = a4 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

private theorem parameter : (segmentParameter lengths 0 : Fin 4 → ℂ) = middle := by
  funext i
  change Fin 4 at i
  fin_cases i
  · change (((((2 : ℕ) : ℝ) / 2 - ((0 : ℕ) : ℝ) : ℝ) : ℂ) + 0) = 1
    norm_num
  · change (((((2 : ℕ) : ℝ) / 2 - ((1 : ℕ) : ℝ) : ℝ) : ℂ) + 0) = 0
    norm_num
  · change (((((2 : ℕ) : ℝ) / 2 - ((2 : ℕ) : ℝ) : ℝ) : ℂ) + 0) = -1
    norm_num
  · change (((((0 : ℕ) : ℝ) / 2 - ((0 : ℕ) : ℝ) : ℝ) : ℂ) + 0) = 0
    norm_num

private theorem coarse : (segmentBlockShape (fun _ => 0) lengths : BlockShape 4) = shape := by
  refine BlockShape.ext_of_size rfl ?_
  intro i
  change Fin 2 at i
  fin_cases i <;> rfl

private theorem middle_regular : IsNormalizedHolomorphicAt.{u,v} F ψ ν a4 (blocks F) middle := by
  apply regular
  intro ij hij
  have : ij = (0, 1) ∨ ij = (0, 2) ∨ ij = (1, 2) :=
    (by decide : ∀ ab ∈ permutationInversions 4 a4,
      ab = (0, 1) ∨ ab = (0, 2) ∨ ab = (1, 2)) ij hij
  rcases this with rfl | rfl | rfl <;> norm_num [middle]

private theorem quotient_move {N : ℕ} {D D' B B' : BlockShape N}
    {a b : Equiv.Perm (Fin D.length)} {a' b' : Equiv.Perm (Fin D'.length)}
    {δ : Blocks.{u,max u v} T D} {δ' : Blocks.{u,max u v} T D'}
    {s : Fin D.length → ℂ} {s' : Fin D'.length → ℂ}
    (h : NormalizedQuotient.{u,v} F ψ ν b a δ (trivialBlocks F B) s)
    (hD : D = D') (hB : B = B') (hb : HEq b b') (ha : HEq a a')
    (hδ : HEq δ δ') (hs : HEq s s') :
    NormalizedQuotient.{u,v} F ψ ν b' a' δ' (trivialBlocks F B') s' := by
  cases hD
  cases hB
  cases hb
  cases ha
  cases hδ
  cases hs
  exact h

private theorem start_eq : permutedParameter (B := C) b4⁻¹ (segmentParameter lengths 0) = start := by
  rw [parameter]
  funext i
  fin_cases i <;> rfl

private theorem middle_eq : permutedParameter (B := C) b4
    (permutedParameter (B := C) b4⁻¹ (segmentParameter lengths 0)) = middle := by
  rw [start_eq]
  funext i
  fin_cases i <;> rfl

private theorem ordered : ∀ i j : Fin 4, i < j → -1 < (start i - start j).re := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [start]

set_option maxHeartbeats 11000000 in
private theorem quotient : NormalizedQuotient.{u,v} F ψ ν b4 a4 (blocks F)
    (trivialBlocks F shape) start := by
  have hd := line_properties.{u,v} F
  have ha : ∀ i j : Fin 4, i < j → -1 < (permutedParameter (B := C) b4⁻¹
      (segmentParameter lengths 0) i - permutedParameter (B := C) b4⁻¹
      (segmentParameter lengths 0) j).re := by rw [start_eq]; exact ordered
  refine quotient_move F ψ ν (rows.{u,v} F ψ ν (fun _ => 0) lengths (fun _ => line F 1)
    (fun _ => ⟨hd.1,hd.2.2⟩) (trivialBlocks F (segmentBlockShape (fun _ => 0) lengths))
    (fun i => row_image F ψ ν (lengths i)) b4 ha ?_) rfl coarse HEq.rfl
    (heq_of_eq reversal) HEq.rfl (heq_of_eq start_eq)
  exact isNormalizedHolomorphicAt_of_heq (S₁ := C) (π₁ := blocks.{u,v} F)
    (σ₁ := a4) (s₁ := middle) rfl HEq.rfl (heq_of_eq reversal.symm)
    HEq.rfl (heq_of_eq middle_eq.symm) (middle_regular F ψ ν)

open Filter _root_.Topology

private abbrev source (t : ℝ) : Fin 4 → ℂ := ![0, -1 + (t : ℂ), 0, 1]
private abbrev swapped (t : ℝ) : Fin 4 → ℂ := ![-1 + (t : ℂ), 0, 1, 0]

private theorem perturb (h : IsNormalizedHolomorphicAt.{u,v} F ψ ν w (blocks F) ![0,-1,0,1]) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ IsNormalizedHolomorphicAt.{u,v} F ψ ν w (blocks F) (source t) := by
  obtain ⟨P,hP,h₀⟩ := h
  have hop := (isOpen_dense_regular P id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id).1
  have hc : Continuous source := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [source] <;> fun_prop
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), P.IsRegularAt (source t) := by
    apply (hc.tendsto 0).eventually
    apply hop.mem_nhds
    change P.IsRegularAt (source 0)
    simpa [source] using h₀
  have he' : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := eventually_lt_nhds zero_lt_one
  obtain ⟨t,⟨hr,ht⟩,hp⟩ := (((he.and he').filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨t,hp,ht,P,hP,hr⟩

private theorem short_bijection (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    NormalizedBijection.{u,v} F ψ ν (b4 * w) (blocks F) (source t) := by
  apply bijective
  intro ij hij
  have : ij = (0, 1) ∨ ij = (0, 2) := (by decide : ∀ ab ∈ permutationInversions 4 (b4 * w),
    ab = (0, 1) ∨ ab = (0, 2)) ij hij
  rcases this with rfl | rfl
  · rw [abs_lt]
    norm_num [source]
    constructor <;> linarith
  · norm_num [source]

private def Onto {N : ℕ} {B : BlockShape N} (r : Equiv.Perm (Fin B.length))
    (δ : Blocks.{u,max u v} T B) (s : Fin B.length → ℂ) : Prop :=
  ∃ A, IsNormalizedValue.{u,v} F ψ ν r δ s A ∧ Function.Surjective A

private theorem onto_of_composite {N : ℕ} {B : BlockShape N}
    {a b : Equiv.Perm (Fin B.length)} {δ : Blocks.{u,max u v} T B} {s : Fin B.length → ℂ}
    (hd : ∀ i, (δ i).representation.IsIrreducible ∧ (δ i).IsAdmissible)
    (h : IsNormalizedHolomorphicAt.{u,v} F ψ ν a δ s)
    (hb : IsNormalizedHolomorphicAt.{u,v} F ψ ν (B := permutedShape B a) b
      (permutedBlocks a δ) (permutedParameter a s))
    (hz : NormalizedBijection.{u,v} F ψ ν (b * a) δ s) :
    Onto.{u,v} F ψ ν (B := permutedShape B a) b (permutedBlocks a δ) (permutedParameter a s) := by
  obtain ⟨X,hX⟩ := h.exists_value
  obtain ⟨Y,hY⟩ := hb.exists_value
  obtain ⟨Z,hZ,hz⟩ := hz
  have hc := normalizedValue_comp normalizedCocycle hd hX hY hZ
  rw [hc] at hz
  refine ⟨Y,hY,fun y => ?_⟩
  obtain ⟨x,hx⟩ := hz.2 y
  exact ⟨X x,hx⟩

private theorem onto_move {N : ℕ} {B B' : BlockShape N}
    {r : Equiv.Perm (Fin B.length)} {r' : Equiv.Perm (Fin B'.length)}
    {δ : Blocks.{u,max u v} T B} {δ' : Blocks.{u,max u v} T B'}
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ}
    (h : Onto.{u,v} F ψ ν r δ s) (hB : B = B') (hr : HEq r r')
    (hδ : HEq δ δ') (hs : HEq s s') : Onto.{u,v} F ψ ν r' δ' s' := by
  cases hB
  cases hr
  cases hδ
  cases hs
  exact h

private theorem last_regular (t : ℝ) :
    IsNormalizedHolomorphicAt.{u,v} F ψ ν b4 (blocks F) (swapped t) := by
  apply regular
  intro ij hij
  have : ij = (2,3) := (by decide : ∀ ab ∈ permutationInversions 4 b4, ab = (2,3)) ij hij
  subst ij
  norm_num [swapped]

set_option maxHeartbeats 8000000 in
private theorem onto_last (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (h : IsNormalizedHolomorphicAt.{u,v} F ψ ν w (blocks F) (source t)) :
    Onto.{u,v} F ψ ν b4 (blocks F) (swapped t) := by
  have hw : permutedParameter (B := C) w (source t) = swapped t := by
    funext i
    fin_cases i <;> rfl
  have hd := line_properties.{u,v} F
  have hb : IsNormalizedHolomorphicAt.{u,v} F ψ ν (B := permutedShape C w) b4
      (permutedBlocks w (blocks F)) (permutedParameter w (source t)) :=
    isNormalizedHolomorphicAt_of_heq (S₁ := C) (π₁ := blocks.{u,v} F)
      (σ₁ := b4) (s₁ := swapped t) rfl HEq.rfl HEq.rfl HEq.rfl
      (heq_of_eq hw.symm) (last_regular.{u,v} F ψ ν t)
  have hz := short_bijection.{u,v} F ψ ν t ht ht'
  have ho := onto_of_composite.{u,v} F ψ ν (B := C) (a := w) (b := b4)
    (δ := blocks.{u,v} F) (s := source t) (fun _ => ⟨hd.1,hd.2.1⟩) h hb hz
  exact onto_move.{u,v} F ψ ν ho rfl HEq.rfl HEq.rfl (heq_of_eq hw)

private theorem onto_tensor {ι : Type} [Finite ι] {V W : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (f : ∀ i, V i →ₗ[ℂ] W i) (hw : ∀ i, Nontrivial (W i))
    (h : Function.Surjective (PiTensorProduct.map f)) (j : ι) : Function.Surjective (f j) := by
  classical
  by_contra hj
  let K (i : ι) : Submodule ℂ (W i) := if i = j then LinearMap.range (f i) else ⊥
  have hq (i : ι) : Nontrivial (W i ⧸ K i) := by
    apply Submodule.Quotient.nontrivial_iff.mpr
    by_cases e : i = j
    · subst i
      simpa [K, LinearMap.range_eq_top] using hj
    · have := hw i
      simp [K,e]
  let g := fun i => (K i).mkQ
  have hg := FiniteTensor.piTensorMap_surjective g (fun i => (K i).mkQ_surjective)
  have hz : (PiTensorProduct.map g).comp (PiTensorProduct.map f) = 0 := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    change PiTensorProduct.map g (PiTensorProduct.map f (PiTensorProduct.tprod ℂ x)) = 0
    rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
    apply MultilinearMap.map_coord_zero _ j
    change (K j).mkQ (f j (x j)) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    simp [K]
  have := FiniteTensor.nontrivial_piTensorProduct hq
  obtain ⟨z,hz'⟩ := exists_ne (0 : PiTensorProduct ℂ (fun i => W i ⧸ K i))
  obtain ⟨x,rfl⟩ := hg.comp h z
  exact hz' (LinearMap.congr_fun hz x)

private theorem eval_onto {N : ℕ} (B : BlockShape N) (π : Blocks.{u,max u v} T B)
    (s : Fin B.length → ℂ) :
    Function.Surjective (fun f : induced T B π s => inducedEval f 1) := by
  let := (T).generalLinearTopologicalGroup N
  let := (T).generalLinearNonarchimedean N
  let := (T).generalLinearLocallyCompactSpace N
  let A := twistedBlocks T B π s
  let σ := twist ((T).parabolicHalfModulus B)
    ((B.blockTensor (fun i => (A i).representation)).comp (B.leviProjection F.Carrier))
  have hσ : IsSmooth σ :=
    (isSmooth_twist_iff _ _ ((T).isOpen_ker_parabolicHalfModulus B)).mpr
      (isSmooth_comp _ (B.leviProjectionContinuous F.Carrier).continuous
        (FiniteTensor.isSmooth_external _ (fun i => (A i).isSmooth)))
  exact Induction.smoothEvaluation_surjective (B.parabolic F.Carrier) σ hσ 1

private theorem onto_block {N : ℕ} (B : BlockShape N)
    (π τ : Blocks.{u,max u v} T B)
    (a : ∀ i, (π i).representation.IntertwiningMap (τ i).representation)
    (ht : ∀ i, Nontrivial (τ i)) (h : Function.Surjective (inducedBlockMap a 0)) :
    ∀ i, Function.Surjective (a i) := by
  refine onto_tensor (fun i => (a i).toLinearMap) ht ?_
  intro y
  obtain ⟨f,hf⟩ := eval_onto F B τ 0 y
  obtain ⟨x,rfl⟩ := h f
  exact ⟨inducedEval x 1,(inducedEval_inducedBlockMap a 0 x 1).symm.trans hf⟩

private theorem surj_conjugate {X Y X' Y' : Type*} {f : X → Y} {g : X' → Y'}
    (a : X' → X) (b : Y' → Y) (ha : Function.Surjective a) (hb : Function.Injective b)
    (hf : Function.Surjective f) (hc : ∀ x, f (a x) = b (g x)) : Function.Surjective g := by
  intro y
  obtain ⟨x,hx⟩ := hf (b y)
  obtain ⟨z,rfl⟩ := ha x
  exact ⟨z, hb ((hc z).symm.trans hx)⟩

open Geometric

set_option maxHeartbeats 10000000 in
private theorem onto_inner {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u,max u v} T (S i)) (σ : ∀ i, Equiv.Perm (Fin (S i).length))
    (z : ∀ i, Fin (S i).length → ℂ)
    (hd : ∀ i j, (δ i j).representation.IsIrreducible ∧ (δ i j).IsAdmissible)
    (hi : ∀ i, IsNormalizedHolomorphicAt.{u,v} F ψ ν (σ i) (δ i) (z i))
    (h : Onto.{u,v} F ψ ν (blockDiagonalPermutation B S σ)
      (Parabolic.flattenedSmoothFamily F T B S δ) (flatParameter B S z)) :
    ∀ i, Onto.{u,v} F ψ ν (σ i) (δ i) (z i) := by
  obtain ⟨_,⟨P,hP,hp,rfl⟩,hs⟩ := h
  unfold IsNormalizedHolomorphicAt IsHolomorphicAt at hi
  choose Q hQ hq using hi
  let S' := blockDiagonalRefinement B S σ
  let τ := fun i => permutedBlocks (σ i) (δ i)
  let t := fun i => permutedParameter (B := S i) (σ i) (z i)
  have ht (i) : Nontrivial (innerBlocks T B S' τ t i) := by
    have hn (j) : Nontrivial (τ i j) := by
      exact CuspidalSupport.nontrivial_of_isIrreducible (τ i j).representation
        (hρ := (hd i ((σ i)⁻¹ j)).1)
    have : Nontrivial (BlockTensor T (S' i) (τ i)) := FiniteTensor.nontrivial_piTensorProduct hn
    exact (eval_onto F (S' i) (τ i) (t i)).nontrivial
  intro i
  refine ⟨(Q i).value (z i), ⟨Q i,hQ i,hq i,rfl⟩, ?_⟩
  refine onto_block F B (innerBlocks T B S δ z) (innerBlocks T B S' τ t)
    (fun g => (Q g).value (z g)) ht ?_ i
  let a := coarseStagesEquiv T B S δ z
  let b := (coarseStagesEquiv T B S' τ t).trans (blockDiagonalTargetCast T B S δ σ z)
  exact surj_conjugate a b a.toLinearEquiv.surjective b.toLinearEquiv.injective hs
    (blockDiagonal_normalized_value_flat ψ ν B S δ σ hd Q hQ P hP z hp hq)

private abbrev pair := BlockShape.singletons 2
private abbrev lines₂ : Blocks.{u,max u v} T pair := trivialBlocks F pair

private theorem ascending_reducible :
    ¬ (induced T pair (lines₂.{u,v} F) ![0,1]).representation.IsIrreducible := by
  let D : SupercuspidalRep.{u,max u v} (F := F.Carrier) (n := 1) :=
    ⟨line F 1, (line_properties F).1, RankinSelberg.HighlyRamified.isSupercuspidal_rankOne
      (line_properties F).2.1⟩
  let Δ : (T).Segment.{max u v,u} := ⟨⟨1, Nat.one_pos, D.isoClass⟩, 1, Nat.one_pos⟩
  have hh : (T).IsSegmentHead Δ (line F 1) := by
    refine ⟨D, rfl, ?_⟩
    exact (isIrreducibleHead_self _ (line_irreducible F 1)).of_equiv
      ((T).singletonSegmentInducedEquiv Nat.one_pos D.obj).symm
  have hl : (complexTwistSegment T 0 Δ).IsLinked (complexTwistSegment T 1 Δ) := by
    have hd : cuspidalComplexTwist T (Complex.I * (((0 : ℂ) - 1).im : ℂ)) (Δ.twist 0).base =
        (Δ.twist 0).base := by simp [cuspidalComplexTwist_zero]
    have hlen : Δ.length = 1 := rfl
    apply (isLinked_complexTwistSegment_iff_of_eq T Δ Δ 0 0 0 1 hd (by norm_num [hlen])).mpr
    exact ⟨⟨1, by norm_num⟩, by norm_num, by norm_num [hlen], by norm_num [hlen]⟩
  have e := induced_isIrreducible_iff_not_isLinked_pair.{u,v} T (by decide : 0 < 2) pair
    (lines₂ F) (fun _ => Δ) (fun _ => rfl) (fun _ => hh) ![0,1]
    (k := 0) (l := 1) (by decide)
  exact fun h => e.mp h hl

private theorem pair_not_onto : ¬ Onto.{u,v} F ψ ν (B := pair) Fin.revPerm (lines₂ F) ![1,0] := by
  rintro ⟨A,hA,ha⟩
  have hs : Antitone (fun i : Fin 2 => ((![1,0] : Fin 2 → ℂ) i).re) := by
    norm_num [Antitone, Fin.forall_fin_two]
  have hr := (langlandsQuotientImage.{u,v} p F ψ ν 2 pair (lines₂ F)
    (fun _ => line_properties F) ![1,0] hs).2 A hA
  have hi := isIrreducible_of_surjective_of_isIrreducible_range A ha hr.1
  have he : permutedParameter (B := pair) Fin.revPerm ![1,0] = ![0,1] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hi
  exact ascending_reducible F hi

private abbrev outer : BlockShape 4 := BlockShape.uniform 2 2 (by decide)
private abbrev refinement : BlockRefinement outer := fun _ => pair
private abbrev swaps : Fin 2 → Equiv.Perm (Fin 2) := ![1, Fin.revPerm]
private abbrev params (t : ℝ) : Fin 2 → Fin 2 → ℂ := ![![-1 + (t : ℂ), 0], ![1, 0]]

private theorem inner_regular (t : ℝ) (i : Fin 2) :
    IsNormalizedHolomorphicAt.{u,v} F ψ ν (swaps i) (lines₂ F) (params t i) := by
  apply normalizedHolomorphic_of_neg_one_lt.{u,v} normalizedCocycle temperedHolomorphy
    ψ ν (lines₂ F) (fun _ => line_properties F)
  intro ij hij
  have : i = 1 ∧ ij = (0,1) := (by decide : ∀ j : Fin 2, ∀ ab ∈ permutationInversions 2 (swaps j),
    j = 1 ∧ ab = (0,1)) i ij hij
  rcases this with ⟨rfl,rfl⟩
  norm_num [params]

private theorem block_perm : (blockDiagonalPermutation outer refinement swaps : Equiv.Perm (Fin 4)) =
    b4 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

private theorem block_params (t : ℝ) : (flatParameter outer refinement (params t) : Fin 4 → ℂ) =
    swapped t := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 8000000 in
private theorem not_onto_last (t : ℝ) : ¬ Onto.{u,v} F ψ ν b4 (blocks F) (swapped t) := by
  intro h
  have hd := line_properties.{u,v} F
  refine pair_not_onto F ψ ν (onto_move F ψ ν (onto_inner F ψ ν outer refinement
    (fun _ => lines₂ F) swaps (params t) (fun _ _ => ⟨hd.1,hd.2.1⟩)
    (inner_regular F ψ ν t) ?_ (1 : Fin 2)) rfl HEq.rfl HEq.rfl HEq.rfl)
  exact onto_move F ψ ν h rfl (heq_of_eq block_perm.symm) HEq.rfl (heq_of_eq (block_params t).symm)

private theorem singular : ¬ IsNormalizedHolomorphicAt.{u,v} F ψ ν w (blocks F) ![0,-1,0,1] := by
  intro h
  obtain ⟨t,ht,ht',hr⟩ := perturb F ψ ν h
  exact not_onto_last F ψ ν t (onto_last F ψ ν t ht ht' hr)

end Example343

open Example343

/-- The top swap is bijective, the middle composite realizes the indicated quotient,
and the dotted operator has no regular value as a family of four exponents. -/
theorem example343Operators : Example343OperatorsStatement.{u,v} := by
  intro p hp F ψ ν
  exact ⟨top_bijection F ψ ν, quotient F ψ ν, singular F ψ ν⟩

end Langlands.Endoscopy.TwistedGL

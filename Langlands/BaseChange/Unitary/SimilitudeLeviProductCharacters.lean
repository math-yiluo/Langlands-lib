import Langlands.BaseChange.Unitary.SimilitudeLeviLinearCharacterNorm
import Langlands.BaseChange.Unitary.SimilitudeChartTorus

/-! # Unramified characters in the product coordinates of a standard Levi -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 300000

open Langlands.GeneralLinear Topology

namespace Langlands.BaseChange.Unitary

section Product

variable {ι : Type*} [Fintype ι] {T : ι → Type*} {A : Type*}
  [∀ i, Monoid (T i)] [Monoid A]

/-- Multiply the leading characters and the last character in product coordinates. -/
def productTorusCharacter (α : ∀ i, T i →* ℂˣ) (β : A →* ℂˣ) :
    ((∀ i, T i) × A) →* ℂˣ :=
  (∏ i, (α i).comp ((Pi.evalMonoidHom T i).comp (MonoidHom.fst _ _))) *
    β.comp (MonoidHom.snd _ _)

@[simp] theorem productTorusCharacter_apply (α : ∀ i, T i →* ℂˣ) (β : A →* ℂˣ)
    (x : (∀ i, T i) × A) :
    productTorusCharacter α β x = (∏ i, α i (x.1 i)) * β x.2 := by
  simp only [productTorusCharacter, MonoidHom.mul_apply, MonoidHom.finsetProd_apply,
    MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
  rfl

@[simp] theorem productLeadingCharacter_productTorusCharacter [DecidableEq ι]
    (α : ∀ i, T i →* ℂˣ) (β : A →* ℂˣ) (j : ι) :
    productLeadingCharacter (productTorusCharacter α β) j = α j := by
  apply MonoidHom.ext
  intro t
  change productTorusCharacter α β (Pi.mulSingle j t, 1) = α j t
  rw [productTorusCharacter_apply, map_one, mul_one]
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
  · change α j (Pi.mulSingle j t j) = α j t
    rw [Pi.mulSingle_eq_same]
  · intro l _ hl
    change α l (Pi.mulSingle j t l) = 1
    rw [Pi.mulSingle_eq_of_ne hl, map_one]

@[simp] theorem productLastCharacter_productTorusCharacter
    (α : ∀ i, T i →* ℂˣ) (β : A →* ℂˣ) :
    productLastCharacter (productTorusCharacter α β) = β := by
  apply MonoidHom.ext
  intro t
  change productTorusCharacter α β (1, t) = β t
  simp

end Product

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)
  (B : BlockShape n) (P : StandardLeviShape C.unitary) (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B)
  (O : Subring S) (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O)

/-- Unramified characters on the leading factors and the middle similitude
torus give an unramified character on the Levi torus. -/
def productMiddleUnramifiedCharacter (i : MiddleBlock B) [NeZero (B.size i.val)]
    (α : ∀ j : LeadingBlock B, C.diagonalBlock (B.size j.val) →* ℂˣ)
    (hα : ∀ (j : LeadingBlock B) (t : C.diagonalBlock (B.size j.val)),
      t ∈ (C.diagonalBlockLevel (B.size j.val)).subgroup → α j t = 1)
    (β : (C.antidiagonalRank (B.size i.val)).UnramifiedCharacter) : C.UnramifiedCharacter :=
  ⟨(productTorusCharacter α β.val).comp (C.leviTorusEquivMiddle B P hP hB i).toMonoidHom, by
    intro t ht
    have h := (C.mem_torusLevel_iff_productMiddle B P hP hB O hO i t).mp ht
    change productTorusCharacter α β.val (C.leviTorusEquivMiddle B P hP hB i t) = 1
    rw [productTorusCharacter_apply, β.property _ h.2, mul_one]
    exact Finset.prod_eq_one fun j _ => hα j _ (h.1 j)⟩

/-- Unramified characters on the leading factors and the multiplier give
an unramified character on the Levi torus with no middle block. -/
def productMultiplierUnramifiedCharacter (h : IsEmpty (MiddleBlock B))
    (α : ∀ j : LeadingBlock B, C.diagonalBlock (B.size j.val) →* ℂˣ)
    (hα : ∀ (j : LeadingBlock B) (t : C.diagonalBlock (B.size j.val)),
      t ∈ (C.diagonalBlockLevel (B.size j.val)).subgroup → α j t = 1)
    (β : (⊤ : Subgroup Sˣ) →* ℂˣ)
    (hβ : ∀ t : (⊤ : Subgroup Sˣ), t.val ∈ O.toSubmonoid.units → β t = 1) :
    C.UnramifiedCharacter :=
  ⟨(productTorusCharacter α β).comp (C.leviTorusEquivMultiplier B P hP hB h).toMonoidHom, by
    intro t ht
    have hlevel := (C.mem_torusLevel_iff_productMultiplier B P hP hB O hO h t).mp ht
    change productTorusCharacter α β (C.leviTorusEquivMultiplier B P hP hB h t) = 1
    rw [productTorusCharacter_apply, hβ _ hlevel.2, mul_one]
    exact Finset.prod_eq_one fun j _ => hα j _ (hlevel.1 j)⟩

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (E : UnramifiedSimilitudeDatum F n) (B : BlockShape n) (P : StandardLeviShape E.base.unitary)
  (hP : ∀ w, P.blocks w = B) (hPL : ∀ w, (E.upperLeviShape P).blocks w = B)
  (hB : B.reverse = B)

local notation "PL" => E.upperLeviShape P
local notation "e₀" => E.base.leviTorusEquivMiddle B P hP hB
local notation "e₁" => E.upper.leviTorusEquivMiddle B PL hPL hB

open private matrixUnitCoordinates from Langlands.BaseChange.Unitary.SimilitudeLeviProductCoordinates

/-- In the middle-block chart the norm on each leading coordinate is its
ordered cyclic norm after base extension. -/
theorem leviTorusEquivMiddle_torusNorm_leading (i : SimilitudeModel.MiddleBlock B)
    (s : E.upper.T) (j : SimilitudeModel.LeadingBlock B) :
    E.linearBlockExtend (B.size j.val) ((e₀ i (E.torusNorm s)).1 j).val =
      orderedNorm (E.linearBlockAction (B.size j.val)) E.degree ((e₁ i s).1 j).val :=
  E.leviBlocks_torusNorm B P hP hPL s j.val

/-- The same leading-coordinate norm formula holds in the multiplier chart. -/
theorem leviTorusEquivMultiplier_torusNorm_leading (h : IsEmpty (SimilitudeModel.MiddleBlock B))
    (s : E.upper.T) (j : SimilitudeModel.LeadingBlock B) :
    E.linearBlockExtend (B.size j.val)
        ((E.base.leviTorusEquivMultiplier B P hP hB h (E.torusNorm s)).1 j).val =
      orderedNorm (E.linearBlockAction (B.size j.val)) E.degree
        ((E.upper.leviTorusEquivMultiplier B PL hPL hB h s).1 j).val :=
  E.leviBlocks_torusNorm B P hP hPL s j.val

set_option maxHeartbeats 1300000 in
/-- The middle torus projection commutes with the norm in the smaller rank. -/
theorem leviTorusEquivMiddle_torusNorm (i : SimilitudeModel.MiddleBlock B)
    [NeZero (B.size i.val)] (s : E.upper.T) :
    (e₀ i (E.torusNorm s)).2 = (E.antidiagonalRank (B.size i.val)).torusNorm (e₁ i s).2 := by
  let D := E.antidiagonalRank (B.size i.val)
  let t₀ : E.base.standardLevi P := ⟨(E.torusNorm s).val,
    E.base.torus_le_standardLevi P (E.torusNorm s).property⟩
  let t₁ : E.upper.standardLevi PL := ⟨s.val, E.upper.torus_le_standardLevi PL s.property⟩
  let x : D.base.G := E.base.leviMiddleProjection B P hP hB i t₀
  let y : D.upper.T := (e₁ i s).2
  apply Subtype.ext
  apply D.isClosedEmbedding_baseChange.injective
  change D.baseChange x = D.baseChange (D.torusNorm y).val
  rw [D.baseChange_torusNorm]
  apply D.upper.matrixUnit_injective
  apply (matrixUnitCoordinates D.upper).injective
  change D.upper.linearMatrix (D.baseChange x) = D.upper.linearMatrix (D.norm y.val)
  have hx : D.upper.linearMatrix (D.baseChange x) =
      E.linearBlockExtend (B.size i.val) (E.base.leviBlocks B P hP t₀ i.val) :=
    congrArg (E.linearBlockExtend (B.size i.val))
      (E.base.linearMatrix_leviMiddleProjection B P hP hB i t₀)
  have hy : D.upper.linearMatrix y.val = E.upper.leviBlocks B PL hPL t₁ i.val :=
    E.upper.linearMatrix_leviMiddleProjection B PL hPL hB i t₁
  have hn : D.upper.linearMatrix (D.norm y.val) =
      orderedNorm (E.linearBlockAction (B.size i.val)) E.degree (D.upper.linearMatrix y.val) :=
    orderedNorm_hom D.upper.linearMatrix D.action (E.linearBlockAction (B.size i.val))
      (fun _ => rfl) D.degree y.val
  exact hx.trans ((E.leviBlocks_torusNorm B P hP hPL s i.val).trans
    ((congrArg (orderedNorm (E.linearBlockAction (B.size i.val)) E.degree) hy.symm).trans hn.symm))

/-- The scalar norm as a homomorphism on the full multiplier subgroups. -/
def scalarNormTop : (⊤ : Subgroup E.extension.Lˣ) →* (⊤ : Subgroup Fˣ) :=
  (E.scalarNorm.comp (⊤ : Subgroup E.extension.Lˣ).subtype).codRestrict
    (⊤ : Subgroup Fˣ) fun _ => Subgroup.mem_top _

/-- The multiplier projection sends the torus norm to the scalar norm. -/
theorem leviTorusEquivMultiplier_torusNorm (h : IsEmpty (SimilitudeModel.MiddleBlock B))
    (s : E.upper.T) :
    (E.base.leviTorusEquivMultiplier B P hP hB h (E.torusNorm s)).2 =
      E.scalarNormTop (E.upper.leviTorusEquivMultiplier B PL hPL hB h s).2 := by
  apply Subtype.ext
  exact E.multiplier_torusNorm s

set_option maxHeartbeats 900000 in
/-- Combining compatible leading characters with a middle character commutes
with pulling back by the torus norm. -/
theorem productMiddleCharacter_torusNorm (i : SimilitudeModel.MiddleBlock B)
    [NeZero (B.size i.val)]
    (α₀ : ∀ j : SimilitudeModel.LeadingBlock B, E.base.diagonalBlock (B.size j.val) →* ℂˣ)
    (α₁ : ∀ j : SimilitudeModel.LeadingBlock B, E.upper.diagonalBlock (B.size j.val) →* ℂˣ)
    (hα : ∀ (s : E.upper.T) (j : SimilitudeModel.LeadingBlock B),
      α₀ j ((e₀ i (E.torusNorm s)).1 j) = α₁ j ((e₁ i s).1 j))
    (β : (E.base.antidiagonalRank (B.size i.val)).T →* ℂˣ) :
    let β₁ : (E.upper.antidiagonalRank (B.size i.val)).T →* ℂˣ :=
      β.comp (E.antidiagonalRank (B.size i.val)).torusNorm
    ((productTorusCharacter α₀ β).comp (e₀ i).toMonoidHom).comp E.torusNorm =
      (productTorusCharacter α₁ β₁).comp (e₁ i).toMonoidHom := by
  intro β₁
  apply MonoidHom.ext
  intro s
  change productTorusCharacter α₀ β (e₀ i (E.torusNorm s)) =
    productTorusCharacter α₁ β₁ (e₁ i s)
  have hβ : β (e₀ i (E.torusNorm s)).2 = β₁ (e₁ i s).2 :=
    congrArg β (E.leviTorusEquivMiddle_torusNorm B P hP hPL hB i s)
  simp only [productTorusCharacter_apply, hα, hβ]

set_option maxHeartbeats 900000 in
/-- With no middle block the last character pulls back by the scalar norm. -/
theorem productMultiplierCharacter_torusNorm (h : IsEmpty (SimilitudeModel.MiddleBlock B))
    (α₀ : ∀ j : SimilitudeModel.LeadingBlock B, E.base.diagonalBlock (B.size j.val) →* ℂˣ)
    (α₁ : ∀ j : SimilitudeModel.LeadingBlock B, E.upper.diagonalBlock (B.size j.val) →* ℂˣ)
    (hα : ∀ (s : E.upper.T) (j : SimilitudeModel.LeadingBlock B),
      α₀ j ((E.base.leviTorusEquivMultiplier B P hP hB h (E.torusNorm s)).1 j) =
        α₁ j ((E.upper.leviTorusEquivMultiplier B PL hPL hB h s).1 j))
    (β : (⊤ : Subgroup Fˣ) →* ℂˣ) :
    ((productTorusCharacter α₀ β).comp
      (E.base.leviTorusEquivMultiplier B P hP hB h).toMonoidHom).comp E.torusNorm =
      (productTorusCharacter α₁ (β.comp E.scalarNormTop)).comp
        (E.upper.leviTorusEquivMultiplier B PL hPL hB h).toMonoidHom := by
  apply MonoidHom.ext
  intro s
  change productTorusCharacter α₀ β (E.base.leviTorusEquivMultiplier B P hP hB h (E.torusNorm s)) =
    productTorusCharacter α₁ (β.comp E.scalarNormTop) (E.upper.leviTorusEquivMultiplier B PL hPL hB h s)
  simp only [productTorusCharacter_apply, MonoidHom.comp_apply,
    hα, E.leviTorusEquivMultiplier_torusNorm B P hP hPL hB h]

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary

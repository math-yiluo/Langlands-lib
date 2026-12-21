import Langlands.Stabilization.Global.HeckeClass

/-! # Transfer of compatible families through auxiliary L-embeddings -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

variable {F : Type} [Field F] [NumberField F]
  {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine J.X.left]

/-- Extension of the prescribed character to the full centre, trivial on rational elements. -/
structure CentreExtension (D : HeckeData F G) where
  char : Subgroup.center (AdelicGroupPoints F G) →ₜ* ℂˣ
  rational : ∀ z, z.val ∈ rationalSubgroup F G → char z = 1
  extendsX : ∀ z : D.X, char ⟨z.val, D.central z.property⟩ = D.χ z

/-- The central value condition at one place. -/
def CentreExtension.Agrees {D : HeckeData F G} (ζ : CentreExtension D)
    (U : HeckeSpectrum F G) (v : FinitePlace F)
    (c : FrobeniusClass (U.L v).toMatrixLGroup) : Prop :=
  ∀ z : Subgroup.center (PlaceGroupPoints F G (.inr v)),
    ∃ w : Subgroup.center (AdelicGroupPoints F G), w.val = atOnePlace F G v z.val ∧
      (ζ.char w).val = U.eval v c z.val

/-- At an unramified place the auxiliary embedding starts on the endoscopic
subgroup of the ambient L-group and lands in the L-group of the auxiliary group. -/
structure FrobeniusEmbedding (U' : HeckeSpectrum F J) (U : HeckeSpectrum F G)
    (v : FinitePlace F) where
  a : UnramifiedWeil → ComplexGL (U.L v).n
  cocycle : IsCocycle (U.L v).toMatrixLGroup a
  char_value : a frobenius = (U.omega v).val
  datum : EndoscopicDatum (U.L v) a
  ξ : datum.group →* (U'.L v).group
  continuous : Continuous ξ
  injective : Function.Injective ξ
  overWeil : ∀ x, (ξ x).val.2 = x.val.2

variable {U' : HeckeSpectrum F J} {U : HeckeSpectrum F G} {v : FinitePlace F}

/-- A single element of the endoscopic subgroup over Frobenius gives both classes. -/
def FrobeniusEmbedding.Matches (E : FrobeniusEmbedding U' U v)
    (c' : FrobeniusClass (U'.L v).toMatrixLGroup)
    (c : FrobeniusClass (U.L v).toMatrixLGroup) : Prop :=
  ∃ x : E.datum.group, ∃ y : FrobeniusLift (U'.L v).toMatrixLGroup,
    ∃ z : FrobeniusLift (U.L v).toMatrixLGroup,
      (E.ξ x).val = (y.val, frobenius) ∧ x.val = (z.val, frobenius) ∧
      Quotient.mk _ y = c' ∧ Quotient.mk _ z = c

variable {D' : HeckeData F J} {D : HeckeData F G}

/-- Unramified inputs of endoscopic transfer. The pullback of a basis test
is written as a finite linear combination of double cosets. -/
structure HeckeTransfer (U' : HeckeSpectrum F J) (D' : HeckeData F J)
    (U : HeckeSpectrum F G) (D : HeckeData F G) where
  bad : Finset (FinitePlace F)
  source : U'.bad ⊆ bad
  target : U.bad ⊆ bad
  embedding : ∀ v ∉ bad, FrobeniusEmbedding U' U v
  pull : ∀ v ∉ bad, PlaceGroupPoints F G (.inr v) → (PlaceGroupPoints F J (.inr v) →₀ ℂ)
  satake : ∀ v (hv : v ∉ bad) c' c, (embedding v hv).Matches c' c →
    ∀ g, U.eval v c g = (pull v hv g).sum (fun x b => b * U'.eval v c' x)
  central : ∀ ζ' : CentreExtension D', ∃ ζ : CentreExtension D,
    ∀ᶠ v in cofinite, ∀ hv : v ∉ bad, ∀ c', ζ'.Agrees U' v c' →
      ∃ c, (embedding v hv).Matches c' c ∧ ζ.Agrees U v c

namespace HeckeTransfer
variable (T : HeckeTransfer U' D' U D)

/-- Transfer of representatives, ignoring finitely many places. -/
def Matches {S' S : Finset (FinitePlace F)} (c' : U'.Family S') (c : U.Family S) : Prop :=
  ∀ᶠ v in cofinite, ∀ hv : v ∉ T.bad, ∀ h' : v ∉ S', ∀ h : v ∉ S,
    (T.embedding v hv).Matches (c'.value v h') (c.value v h)

/-- The correspondence on the enlarged sets. -/
def Related (a' : U'.CA D') (a : U.CA D) : Prop :=
  ∃ (S' S : Finset (FinitePlace F)) (c' : U'.Family S') (c : U.Family S),
    c'.toClass = a'.val ∧ c.toClass = a.val ∧ T.Matches c' c

private theorem exists_related (a' : U'.CA D') : ∃ a : U.CA D, T.Related a' a := by
  obtain ⟨S', c', hc', ec'⟩ := a'.property
  obtain ⟨χ', rat', ext', loc'⟩ := hc'
  let ζ' : CentreExtension D' := ⟨χ', rat', ext'⟩
  obtain ⟨ζ, hζ⟩ := T.central ζ'
  have existsLocal : ∀ᶠ v in cofinite, ∀ hv : v ∉ T.bad, ∀ h' : v ∉ S',
      ∃ c, (T.embedding v hv).Matches (c'.value v h') c ∧ ζ.Agrees U v c := by
    filter_upwards [loc', hζ] with v l m hv h'
    exact m hv _ (l h')
  obtain ⟨V, hV⟩ : ∃ V : Finset (FinitePlace F), ∀ v ∉ V, ∀ hv : v ∉ T.bad,
      ∀ h' : v ∉ S', ∃ c, (T.embedding v hv).Matches (c'.value v h') c ∧ ζ.Agrees U v c := by
    rw [eventually_cofinite] at existsLocal
    exact ⟨existsLocal.toFinset, fun v h => of_not_not (fun k => h (existsLocal.mem_toFinset.mpr k))⟩
  let S := V ∪ (T.bad ∪ S')
  have bad : ∀ v ∉ S, v ∉ T.bad := fun v h k => h (by simp [S, k])
  have old : ∀ v ∉ S, v ∉ S' := fun v h k => h (by simp [S, k])
  have lifts := fun v (h : v ∉ S) => hV v (fun k => h (by simp [S, k])) (bad v h) (old v h)
  let c : U.Family S := ⟨T.target.trans (by intro v hv; simp [S, hv]),
    fun v h => (lifts v h).choose⟩
  have hc : c.Compatible D := ⟨ζ.char, ζ.rational, ζ.extendsX,
    Eventually.of_forall fun v h => (lifts v h).choose_spec.2⟩
  exact ⟨⟨c.toClass, S, c, hc, rfl⟩, S', S, c', c, ec', rfl,
    Eventually.of_forall fun v _ _ h => (lifts v h).choose_spec.1⟩

private theorem unique_related (a' : U'.CA D') (a b : U.CA D)
    (h : T.Related a' a) (k : T.Related a' b) : a = b := by
  obtain ⟨S', S, c', c, ec', ec, hc⟩ := h
  obtain ⟨R', R, d', d, ed', ed, hd⟩ := k
  have e : U'.almostEqual.r ⟨S', c'⟩ ⟨R', d'⟩ := Quotient.exact (ec'.trans ed'.symm)
  apply Subtype.ext
  rw [← ec, ← ed]
  apply Quotient.sound
  have hbad : ∀ᶠ v in cofinite, v ∉ T.bad := T.bad.finite_toSet.compl_mem_cofinite
  have hs : ∀ᶠ v in cofinite, v ∉ S' := S'.finite_toSet.compl_mem_cofinite
  have hr : ∀ᶠ v in cofinite, v ∉ R' := R'.finite_toSet.compl_mem_cofinite
  unfold Matches at hc hd
  change ∀ᶠ v in cofinite, ∀ h : v ∉ S, ∀ k : v ∉ R, c.value v h = d.value v k
  change ∀ᶠ v in cofinite, ∀ h : v ∉ S', ∀ k : v ∉ R', c'.value v h = d'.value v k at e
  filter_upwards [hbad, hs, hr, hc, hd, e] with v hv s r m n eq i j
  apply U.separates v (fun h => hv (T.target h))
  funext g
  rw [T.satake v hv _ _ (m hv s i) g, T.satake v hv _ _ (n hv r j) g, eq s r]

/-- The map `c' ↦ c` together with its representative-independent graph. -/
def transfer : {f : U'.CA D' → U.CA D // ∀ a' a, f a' = a ↔ T.Related a' a} := by
  refine ⟨fun a' => (T.exists_related a').choose, fun a' a => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact (T.exists_related a').choose_spec
  · exact T.unique_related a' _ a (T.exists_related a').choose_spec

end HeckeTransfer
end Langlands.Stabilization.Global

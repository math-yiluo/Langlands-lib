import Langlands.Representation.Unramified.ProductInducedHecke
import Langlands.Representation.Twist.CommonCharacterSubquotient
import Langlands.Representation.Unramified.EigenvalueScaling
import Langlands.Representation.Classification.CuspidalProductContragredient
import Langlands.Representation.Twist.AlgebraProof
import Langlands.Representation.Twist.SmoothProof

/-!
# Unramified determinant twists of principal series and of block products

For an unramified character `χ_u` of `F^×` with `χ_u(ϖ) = u`, twisting by `χ_u ∘ det`
commutes with normalized block induction, and the twist of the unramified principal series of
a tuple `z` is the principal series of `u • z`. Hence a twist of a subquotient of the principal
series of `z` is a subquotient of the principal series of `u • z`, and every standard spherical
Hecke operator acts on the fixed vectors of a smooth subquotient of a normalized induction of
twisted blocks by the standard Hecke scalar of the sum of the scaled block spectra
(`twistedBlockSpectrum`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

open scoped BigOperators

namespace Langlands.Unramified.UnramifiedTwistHecke

open Correspondence GeneralLinear Geometric

universe uF uV uW

section Products

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- `χ_u ∘ det` of a block-diagonal element is the product over the blocks. -/
theorem determinantUnramifiedCharacter_leviEmbedding {n : ℕ} (B : BlockShape n) (u : ℂˣ)
    (m : B.Levi F.Carrier) :
    T.determinantUnramifiedCharacter n u (B.leviEmbedding F.Carrier m) =
      ∏ i, T.determinantUnramifiedCharacter (B.size i) u (m i) := by
  change T.unramifiedCharacter u (determinant (B.leviEmbedding F.Carrier m)) =
    ∏ i, T.unramifiedCharacter u (determinant (m i))
  rw [Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding, map_prod]

/-- `χ_u ∘ det` of an upper block parabolic element is the product over its Levi blocks. -/
theorem determinantUnramifiedCharacter_parabolic {n : ℕ} (B : BlockShape n) (u : ℂˣ)
    (g : B.parabolic F.Carrier) :
    T.determinantUnramifiedCharacter n u g.val =
      ∏ i, T.determinantUnramifiedCharacter (B.size i) u (B.leviProjection F.Carrier g i) := by
  change T.unramifiedCharacter u (determinant g.val) =
    ∏ i, T.unramifiedCharacter u (determinant (B.leviProjection F.Carrier g i))
  rw [Classification.CuspidalProductContragredient.determinant_parabolic, map_prod]

/-- **Twisting commutes with normalized block induction.**
`(χ_u ∘ det) ⊗ (σ_1 × ⋯ × σ_k) ≅ ((χ_u ∘ det) ⊗ σ_1) × ⋯ × ((χ_u ∘ det) ⊗ σ_k)`. -/
theorem nonempty_twist_productEquiv {n : ℕ} (B : BlockShape n) (u : ℂˣ)
    {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (V i)) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    Nonempty ((twist (T.determinantUnramifiedCharacter n u)
        (T.normalizedProductInduced B σ)).Equiv
      (T.normalizedProductInduced B
        (fun i => twist (T.determinantUnramifiedCharacter (B.size i) u) (σ i)))) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  let := T.leviTopologicalGroup B
  let χn : Induction.SmoothCharacter ℂ (GeneralLinear n F.Carrier) :=
    ⟨T.determinantUnramifiedCharacter n u, T.isOpen_ker_determinantUnramifiedCharacter n u⟩
  let χL : Induction.SmoothCharacter ℂ (B.Levi F.Carrier) :=
    ⟨(T.determinantUnramifiedCharacter n u).comp (B.leviEmbedding F.Carrier),
      (T.isOpen_ker_determinantUnramifiedCharacter n u).preimage
        (T.blockLeviEmbedding B).continuous⟩
  have hcoord (i : Fin B.length) :
      (χL.coordinate i).toMonoidHom = T.determinantUnramifiedCharacter (B.size i) u := by
    apply MonoidHom.ext
    intro g
    change T.determinantUnramifiedCharacter n u
      (B.leviEmbedding F.Carrier (Pi.mulSingle i g)) = _
    rw [determinantUnramifiedCharacter_leviEmbedding, Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      rw [Pi.mulSingle_eq_of_ne hji, map_one]
    · simp
  have htensor : B.blockTensor
        (fun i => twist (T.determinantUnramifiedCharacter (B.size i) u) (σ i)) =
      twist χL.toMonoidHom (B.blockTensor σ) := by
    simpa only [hcoord] using χL.external_coordinate_twist σ
  let ρ := twist (T.parabolicHalfModulus B)
    ((B.blockTensor σ).comp (B.leviProjection F.Carrier))
  have hτ : twist (χn.toMonoidHom.comp (B.parabolic F.Carrier).subtype) ρ =
      twist (T.parabolicHalfModulus B)
        ((B.blockTensor
          (fun i => twist (T.determinantUnramifiedCharacter (B.size i) u) (σ i))).comp
          (B.leviProjection F.Carrier)) := by
    rw [htensor]
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro v
    change (T.determinantUnramifiedCharacter n u g.val : ℂ) •
        ((T.parabolicHalfModulus B g : ℂ) • B.blockTensor σ (B.leviProjection F.Carrier g) v) =
      (T.parabolicHalfModulus B g : ℂ) •
        ((T.determinantUnramifiedCharacter n u
          (B.leviEmbedding F.Carrier (B.leviProjection F.Carrier g)) : ℂ) •
            B.blockTensor σ (B.leviProjection F.Carrier g) v)
    rw [determinantUnramifiedCharacter_parabolic, determinantUnramifiedCharacter_leviEmbedding]
    exact smul_comm _ _ _
  exact ⟨(Induction.smoothInductionTwistEquiv (B.parabolic F.Carrier) χn ρ).trans
    (Induction.smoothInducedEquiv _ (equivOfRepresentationEq hτ))⟩

end Products


/-- The spectrum of a product of twisted blocks: for block spectra `s_i` of `GL_(m_i + 1)` and
twisting values `u_i`, the spectrum of `GL_(r+1)` whose multiset is
`u_1 • s_1 + ⋯ + u_k • s_k`, each eigenvalue of `s_i` multiplied by `u_i`. -/
def twistedBlockSpectrum {r k : ℕ} (m : Fin k → ℕ) (hm : ∑ i, (m i + 1) = r + 1)
    (u : Fin k → ℂˣ) (s : ∀ i, Eigenvalues (m i + 1)) : Eigenvalues (r + 1) :=
  ProductInducedHecke.blockSpectrum m hm (fun i => Eigenvalues.scale (u i) (s i))

@[simp] theorem coe_twistedBlockSpectrum {r k : ℕ} (m : Fin k → ℕ)
    (hm : ∑ i, (m i + 1) = r + 1) (u : Fin k → ℂˣ) (s : ∀ i, Eigenvalues (m i + 1)) :
    (twistedBlockSpectrum m hm u s : Multiset ℂˣ) =
      ∑ i, (Eigenvalues.scale (u i) (s i) : Multiset ℂˣ) :=
  rfl

section PrincipalSeries

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance unramifiedTwistFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance unramifiedTwistFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance unramifiedTwistFieldLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance unramifiedTwistGeneralLinearTopology (n : ℕ) :
    TopologicalSpace (GeneralLinear n F.Carrier) := F.canonicalGeneralLinearTopology n
local instance unramifiedTwistGeneralLinearTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (GeneralLinear n F.Carrier) := F.canonicalGeneralLinearTopologicalGroup n
local instance unramifiedTwistGeneralLinearT2 (n : ℕ) : T2Space (GeneralLinear n F.Carrier) :=
  F.canonicalGeneralLinearT2Space n
local instance unramifiedTwistGeneralLinearMeasurable (n : ℕ) :
    MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance unramifiedTwistGeneralLinearBorel (n : ℕ) :
    BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩

/-- The twist of the `GL_1` character with uniformizer value `z` by `χ_u` is the character with
uniformizer value `u z`. -/
theorem twist_characterRepresentation_character (u z : ℂˣ) :
    twist (F.canonicalTopologicalData.determinantUnramifiedCharacter 1 u)
        (characterRepresentation (determinantQuasiCharacter F 1 (character F z))) =
      characterRepresentation (determinantQuasiCharacter F 1 (character F (u * z))) := by
  rw [characterRepresentation, twist_twist, characterRepresentation]
  congr 1
  apply MonoidHom.ext
  intro g
  change F.canonicalTopologicalData.determinantUnramifiedCharacter 1 u g *
      character F z (determinant g) = character F (u * z) (determinant g)
  simp only [Langlands.PadicField.TopologicalData.determinantUnramifiedCharacter_apply,
    character_apply, mul_zpow]

/-- **Unramified twists of unramified principal series.**
`(χ_u ∘ det) ⊗ i(χ_(z_1), …, χ_(z_(r+1))) ≅ i(χ_(u z_1), …, χ_(u z_(r+1)))`. -/
theorem nonempty_twist_principalSeriesOfTuple_equiv {r : ℕ} (u : ℂˣ) (z : Fin (r + 1) → ℂˣ) :
    Nonempty ((twist (F.canonicalTopologicalData.determinantUnramifiedCharacter (r + 1) u)
        (principalSeriesOfTuple F z)).Equiv (principalSeriesOfTuple F (fun j => u * z j))) := by
  obtain ⟨e⟩ := nonempty_twist_productEquiv F.canonicalTopologicalData (borelShape r) u
    (fun j => characterRepresentation (determinantQuasiCharacter F 1 (character F (z j))))
  exact ⟨e.trans (F.canonicalTopologicalData.normalizedProductInducedEquiv (borelShape r)
    (fun j => equivOfRepresentationEq (twist_characterRepresentation_character F u (z j))))⟩

/-- If `σ` is a subquotient of the principal series of `z`, then its twist by `χ_u ∘ det` is a
subquotient of the principal series of `u • z`. -/
theorem isSubquotientOf_principalSeriesOfTuple_twist {r : ℕ} (u : ℂˣ) {z : Fin (r + 1) → ℂˣ}
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V}
    (h : IsSubquotientOf (principalSeriesOfTuple F z) σ) :
    IsSubquotientOf (principalSeriesOfTuple F (fun j => u * z j))
      (twist (F.canonicalTopologicalData.determinantUnramifiedCharacter (r + 1) u) σ) := by
  obtain ⟨e⟩ := nonempty_twist_principalSeriesOfTuple_equiv F u z
  exact WeylBranchPieces.IsSubquotient.of_equiv_left e.symm (Langlands.Automorphic.StableTwist.isSubquotientOf_twist _ h)

/-- A twist of a smooth representation by `χ_u ∘ det` is smooth. -/
theorem isSmooth_twist_determinantUnramifiedCharacter {n : ℕ} (u : ℂˣ)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ (GeneralLinear n F.Carrier) V} (hσ : IsSmooth σ) :
    IsSmooth (twist (F.canonicalTopologicalData.determinantUnramifiedCharacter n u) σ) :=
  (isSmooth_twist_iff _ σ
    (F.canonicalTopologicalData.isOpen_ker_determinantUnramifiedCharacter n u)).mpr hσ

/-- **Hecke scalars on subquotients of products of twisted blocks.** Let each smooth `σ_i` be a
subquotient of the principal series of `z_i`, and let `π` be a smooth subquotient of the
normalized induction of the twists `(χ_(u_i) ∘ det) ⊗ σ_i`. Every standard double-coset operator
acts on the `GL_(r+1)(O_F)`-fixed vectors of `π` by the standard Hecke scalar of any spectrum
`t` whose multiset is the sum of the scaled spectra `u_i • z_i`. -/
theorem cornerAction_of_isSubquotientOf_twistedProductInduced
    (r k : ℕ) (m : Fin k → ℕ) (hm : ∑ i, (m i + 1) = r + 1)
    {V : Fin k → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (m i + 1) F.Carrier) (V i))
    (hσ : ∀ i, IsSmooth (σ i)) (z : ∀ i, Fin (m i + 1) → ℂˣ)
    (hz : ∀ i, IsSubquotientOf (principalSeriesOfTuple F (z i)) (σ i)) (u : Fin k → ℂˣ)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W) (hπ : IsSmooth π)
    (hsub : IsSubquotientOf
      (F.canonicalNormalizedProductInduced ⟨k, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩
        (fun i => twist (F.canonicalTopologicalData.determinantUnramifiedCharacter (m i + 1) (u i))
          (σ i)))
      π)
    (t : Eigenvalues (r + 1))
    (ht : (t : Multiset ℂˣ) =
      ∑ i, (Eigenvalues.scale (u i) (Eigenvalues.ofTuple (z i)) : Multiset ℂˣ))
    (i : Fin (r + 2)) (v : fixedVectors π (sphericalSubgroup F r)) :
    (Hecke.cornerAction (sphericalHaar F r) π hπ (sphericalOpenSubgroup F r)
        (sphericalOpenSubgroup_isCompact F r) (standardHeckeElement F r i) v : W) =
      standardHeckeScalar F t i • (v : W) := by
  refine ProductInducedHecke.cornerAction_of_isSubquotientOf_productInduced F r k m hm
    (fun i => twist (F.canonicalTopologicalData.determinantUnramifiedCharacter (m i + 1) (u i))
      (σ i))
    (fun i => isSmooth_twist_determinantUnramifiedCharacter F (u i) (hσ i))
    (fun i j => u i * z i j)
    (fun i => isSubquotientOf_principalSeriesOfTuple_twist F (u i) (hz i))
    π hπ hsub t ?_ i v
  rw [ht]
  simp only [Eigenvalues.scale_ofTuple]

/-- **Hecke scalars on subquotients of products of twisted spherical blocks.** Let `σ_i` be
actual irreducible admissible representations of `GL_(m_i + 1)(F)` with spherical spectra `s_i`,
and `π` a smooth subquotient of the normalized induction of the twists `(χ_(u_i) ∘ det) ⊗ σ_i`.
Every standard double-coset operator acts on the `GL_(r+1)(O_F)`-fixed vectors of `π` by the
standard Hecke scalar of any spectrum `t` with multiset `u_1 • s_1 + ⋯ + u_k • s_k`. -/
theorem cornerAction_of_isSubquotientOf_twistedProductInduced_of_hasSphericalSpectrum
    (r k : ℕ) (m : Fin k → ℕ) (hm : ∑ i, (m i + 1) = r + 1)
    (σ : ∀ i, AutomorphicObject.{uF, uV} F (m i).succPNat)
    (s : ∀ i, Eigenvalues (m i + 1))
    (hs : ∀ i, HasSphericalSpectrum F (σ i) (s i)) (u : Fin k → ℂˣ)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W) (hπ : IsSmooth π)
    (hsub : IsSubquotientOf
      (F.canonicalNormalizedProductInduced ⟨k, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩
        (fun i => twist (F.canonicalTopologicalData.determinantUnramifiedCharacter (m i + 1) (u i))
          (σ i).obj.representation))
      π)
    (t : Eigenvalues (r + 1))
    (ht : (t : Multiset ℂˣ) = ∑ i, (Eigenvalues.scale (u i) (s i) : Multiset ℂˣ))
    (i : Fin (r + 2)) (v : fixedVectors π (sphericalSubgroup F r)) :
    (Hecke.cornerAction (sphericalHaar F r) π hπ (sphericalOpenSubgroup F r)
        (sphericalOpenSubgroup_isCompact F r) (standardHeckeElement F r i) v : W) =
      standardHeckeScalar F t i • (v : W) := by
  choose z hz hzc using hs
  refine cornerAction_of_isSubquotientOf_twistedProductInduced F r k m hm
    (fun i => (σ i).obj.representation) (fun i => (σ i).obj.isSmooth) z (fun i => (hzc i).2)
    u π hπ hsub t ?_ i v
  rw [ht]
  exact Finset.sum_congr rfl fun i _ => by rw [hz i]

/-- The same, with the spectrum written as `twistedBlockSpectrum m hm u s`. -/
theorem cornerAction_of_isSubquotientOf_twistedProductInduced_eq_twistedBlockSpectrum
    (r k : ℕ) (m : Fin k → ℕ) (hm : ∑ i, (m i + 1) = r + 1)
    (σ : ∀ i, AutomorphicObject.{uF, uV} F (m i).succPNat)
    (s : ∀ i, Eigenvalues (m i + 1))
    (hs : ∀ i, HasSphericalSpectrum F (σ i) (s i)) (u : Fin k → ℂˣ)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W) (hπ : IsSmooth π)
    (hsub : IsSubquotientOf
      (F.canonicalNormalizedProductInduced ⟨k, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩
        (fun i => twist (F.canonicalTopologicalData.determinantUnramifiedCharacter (m i + 1) (u i))
          (σ i).obj.representation))
      π)
    (i : Fin (r + 2)) (v : fixedVectors π (sphericalSubgroup F r)) :
    (Hecke.cornerAction (sphericalHaar F r) π hπ (sphericalOpenSubgroup F r)
        (sphericalOpenSubgroup_isCompact F r) (standardHeckeElement F r i) v : W) =
      standardHeckeScalar F (twistedBlockSpectrum m hm u s) i • (v : W) :=
  cornerAction_of_isSubquotientOf_twistedProductInduced_of_hasSphericalSpectrum F r k m hm σ s hs
    u π hπ hsub _ (coe_twistedBlockSpectrum m hm u s) i v

end PrincipalSeries

end Langlands.Unramified.UnramifiedTwistHecke

import Langlands.Endoscopy.TransferFactor.Toral
import Langlands.GroupScheme.Reductive.RootDatumGaloisRoots
import Langlands.GroupScheme.Lie.RootOrbitCharacterAction
import Langlands.GroupScheme.Rational.IndependentWeightProductProof
import Langlands.GroupScheme.Rational.RootSupportFiniteness
import Langlands.GroupScheme.Rational.RelativeRootNegationProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCharacters

/-! # The toral data of Langlands–Shelstad for actual maximal tori

The character lattice `X^*(T_K)` of a torus over `F` split by `K`, with its `Aut(K/F)`-action,
the roots of a maximal torus of a connected reductive group as a Galois root set, the character
values of `F`-points, and the factors `Δ_II`, `Δ_IV` of Langlands–Shelstad (3.3), (3.6) for
actual tori.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Endoscopy.TransferFactor

universe u

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

/-- The character lattice `X^*(T_K)` of the base change of `T` to `K`. -/
abbrev splitCharacters (T : CommGroupScheme (Spec (CommRingCat.of F))) : Type u :=
  characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)

/-- The values `χ(γ) ∈ K^×` of the characters of `T_K` at an `F`-point `γ` of `T`. -/
def pointValues (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (γ : Lie.AffinePoints T.toGrp F) : Multiplicative (splitCharacters F K T) →* Kˣ where
  toFun χ := Lie.characterValue (Multiplicative.toAdd χ) (rationalBaseChangePoint F K T γ)
  map_one' := by simp
  map_mul' χ ψ := IndependentWeightProduct.characterValue_add _ _ _

/-- `pointValues` is a rational point in the sense of `IsRationalPoint`: `(σχ)(γ) = σ(χ(γ))`. -/
theorem isRationalPoint_pointValues (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (γ : Lie.AffinePoints T.toGrp F) :
    IsRationalPoint (characterLattice.galoisRepresentation F K T) (pointValues F K T γ) :=
  fun σ χ => characterValue_galoisRepresentation_rationalBaseChangePoint F K T σ χ γ

section Roots

variable {F K} {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local instance baseChangeAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

variable (K) in
/-- The roots of `T_K` in `G_K` for a homomorphism `i : T → G` over `F`. -/
def rootSet (i : T.toGrp ⟶ G) : Set (splitCharacters F K T) :=
  roots (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map i)

variable (K) in
/-- The roots of `T_K` in `G_K` for a homomorphism `i : T → G` over `F`, as a finite set
(empty if the set of roots is infinite, which does not happen for a maximal torus of a connected
reductive group split by `K`, by `rootFinset_isGaloisRootSet`). -/
def rootFinset (i : T.toGrp ⟶ G) : Finset (splitCharacters F K T) := by
  classical
  exact if h : (rootSet K i).Finite then
    h.toFinset else ∅

theorem mem_rootFinset {i : T.toGrp ⟶ G}
    (h : (rootSet K i).Finite)
    {α : splitCharacters F K T} :
    α ∈ rootFinset K i ↔ α ∈ rootSet K i := by
  classical
  simp [rootFinset, h]

/-- For a connected reductive `G` and `T_K` split, the roots of `T_K` in `G_K` are finite. -/
theorem roots_baseChange_finite (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp) :
    (rootSet K i).Finite := by
  have hGK := hG.baseChange_fieldPoint (algebraBaseMap F K)
  have : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := hGK.smooth
  exact (hT.finite_weightSupport _).subset fun _ h => h.2

/-- For a maximal torus `i` of a connected reductive `G` with `T_K` split, the roots of `T_K`
in `G_K` are stable under negation. -/
theorem neg_mem_roots_baseChange (hG : IsConnectedReductive G) {i : T.toGrp ⟶ G}
    (hi : IsMaximalTorus i)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    {α : splitCharacters F K T}
    (hα : α ∈ rootSet K i) :
    -α ∈ rootSet K i := by
  have hGK := hG.baseChange_fieldPoint (algebraBaseMap F K)
  have : Smooth G.X.hom := hG.smooth
  have hiK := (maximalTorusBaseChange F K G T i hi.1 hi.2.1).1 hi
  exact neg_mem_roots_of_split_maximalTorus hGK hT _ hiK hα

/-- The roots of a maximal torus of a connected reductive group, split by `K`, form a Galois root
set: stable under `Aut(K/F)` and negation, and not containing `0`. -/
theorem rootFinset_isGaloisRootSet (hG : IsConnectedReductive G) {i : T.toGrp ⟶ G}
    (hi : IsMaximalTorus i)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp) :
    IsGaloisRootSet (characterLattice.galoisRepresentation F K T) (rootFinset K i) := by
  have hfin := roots_baseChange_finite hG i hT
  refine ⟨fun σ α hα => ?_, fun α hα => ?_, fun h0 => ?_⟩
  · rw [mem_rootFinset hfin] at hα ⊢
    exact (mem_roots_galois_iff F K i σ α).2 hα
  · rw [mem_rootFinset hfin] at hα ⊢
    exact neg_mem_roots_baseChange hG hi hT hα
  · rw [mem_rootFinset hfin] at h0
    exact h0.1 rfl

end Roots

section Endoscopic

variable {F K} {T TH : CommGroupScheme (Spec (CommRingCat.of F))}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

variable (K) in
/-- The roots of `T_K` in `G_K` coming from `H` through a homomorphism `f : T_H → T`: the roots
`α` whose pullback `α ∘ f_K` is a root of `T_{H,K}` in `H_K`. For an isomorphism `f` this is the
image of the roots of `T_H` in `H`. -/
def rootFinsetFrom (i : T.toGrp ⟶ G) (j : TH.toGrp ⟶ H) (f : TH ⟶ T) :
    Finset (splitCharacters F K T) := by
  classical
  exact (rootFinset K i).filter fun α =>
    characterLattice.precompose ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f) α ∈
      rootSet K j

/-- The roots coming from `H` are stable under `Aut(K/F)`. -/
theorem rootFinsetFrom_galois {i : T.toGrp ⟶ G} {j : TH.toGrp ⟶ H} {f : TH ⟶ T}
    (hfin : (rootSet K i).Finite) (σ : K ≃ₐ[F] K) {α : splitCharacters F K T}
    (hα : α ∈ rootFinsetFrom K i j f) :
    characterLattice.galoisRepresentation F K T σ α ∈ rootFinsetFrom K i j f := by
  classical
  simp only [rootFinsetFrom, Finset.mem_filter, mem_rootFinset hfin] at hα ⊢
  refine ⟨(mem_roots_galois_iff F K i σ α).2 hα.1, ?_⟩
  have h := characterLattice.galoisRepresentation_precompose F K f σ α
  change (CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫
    characterLattice.galoisRepresentation F K T σ α ∈ rootSet K j
  rw [← h]
  exact (mem_roots_galois_iff F K j σ _).2 hα.2

/-- The roots coming from `H` are stable under negation when the roots of `T` in `G` and of
`T_H` in `H` are. -/
theorem rootFinsetFrom_neg {i : T.toGrp ⟶ G} {j : TH.toGrp ⟶ H} {f : TH ⟶ T}
    (hfin : (rootSet K i).Finite) (hi : ∀ α ∈ rootSet K i, -α ∈ rootSet K i)
    (hj : ∀ β ∈ rootSet K j, -β ∈ rootSet K j) {α : splitCharacters F K T}
    (hα : α ∈ rootFinsetFrom K i j f) : -α ∈ rootFinsetFrom K i j f := by
  classical
  simp only [rootFinsetFrom, Finset.mem_filter, mem_rootFinset hfin, map_neg] at hα ⊢
  exact ⟨hi α hα.1, hj _ hα.2⟩

/-- The image `f(γ_H)` of an `F`-point of `T_H` under `f : T_H → T`. -/
def pointImage (f : TH ⟶ T) (γH : Lie.AffinePoints TH.toGrp F) : Lie.AffinePoints T.toGrp F :=
  γH ≫ (CommGroupScheme.groupHom f).hom.hom

variable (K) in
/-- The factor `Δ_II` of Langlands–Shelstad (3.3) for a maximal torus `i : T → G`, a torus
`j : T_H → H` with a homomorphism `f : T_H → T` (an admissible embedding), `a`-data `a` and
`χ`-data `χ` for the roots of `T_K`, at the point `γ = f(γ_H)`. -/
def deltaIIOf (i : T.toGrp ⟶ G) (j : TH.toGrp ⟶ H) (f : TH ⟶ T)
    (a : splitCharacters F K T → Kˣ) (χ : splitCharacters F K T → Kˣ → ℂˣ)
    (γH : Lie.AffinePoints TH.toGrp F) : ℂ :=
  deltaII (characterLattice.galoisRepresentation F K T) (rootFinset K i)
    (rootFinsetFrom K i j f) a χ (pointValues F K T (pointImage f γH))

variable (K) in
/-- The factor `Δ_IV = D_{G}(γ) D_H(γ_H)⁻¹` of Langlands–Shelstad (3.6), with `γ = f(γ_H)`, each
discriminant computed from the roots of the corresponding torus and the absolute value `v`. -/
def deltaIVOf (v : AbsoluteValue F ℝ) (i : T.toGrp ⟶ G) (j : TH.toGrp ⟶ H) (f : TH ⟶ T)
    (γH : Lie.AffinePoints TH.toGrp F) : ℝ :=
  weylDiscriminant v (rootFinset K i) (pointValues F K T (pointImage f γH)) /
    weylDiscriminant v (rootFinset K j) (pointValues F K TH γH)

end Endoscopic

end Langlands.Endoscopy.TransferFactor

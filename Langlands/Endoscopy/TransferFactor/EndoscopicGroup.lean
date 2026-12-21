import Langlands.Endoscopy.TransferFactor.DeltaIIITwo
import Langlands.Endoscopy.TransferFactor.SplittingInvariant
import Langlands.Endoscopy.Data.TorusElement

/-! # Endoscopic groups and admissible embeddings of maximal tori

Langlands–Shelstad, *On the definition of transfer factors*, §§1.2–1.3. A quasi-split group `H`
over `F` with an `F`-splitting is tied to a matrix model `grp ⊆ GL_n(ℂ) × W` of an L-group by a
Γ-splitting of `grp ∩ (GL_n × 1)` whose torus is the dual of the torus of the splitting of `H`;
for the group `𝓗 = D.group` of an endoscopic datum `D` this says that the dual group of `H` is
`D.dual` with the action of `W` given by `𝓗`. Admissible embeddings `T_H → T` of maximal tori,
images (norms) of elements, and the embedding of `T̂` in `D.dual` which carries `s` to `s_T` are
defined from these splittings.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Multiplicative Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u v

local instance endoscopicBaseChangeAffine {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

section DualGroup

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {W : Type v} [Group W] {n : ℕ} (grp : Subgroup (ComplexGL n × W))
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (d : GaloisPinningData F K G) (q : W →* (K ≃ₐ[F] K))

/-- The dual torus `T̂ = Hom(X_*(T̄_K), ℂ^×)` of the torus `T̄` of the pinning data `d`, whose
characters are the cocharacters of `T̄_K`. -/
abbrev PinnedDualTorus : Type u :=
  Multiplicative (cocharacterLattice d.toSplitPinning.torus) →* ℂˣ

/-- `grp ⊆ GL_n(ℂ) × W` is a matrix model of the L-group of the quasi-split group `G` with the
`F`-splitting `d` (LS §1.2; Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §1.2):

* `d` is an `F`-splitting `(B̄, T̄, {X_α})` of `G`;
* `j` is an isomorphism of `T̂` onto a maximal torus `𝒯` of the dual group `grp ∩ (GL_n × 1)`
  whose roots are exactly the coroots of `(G_K, T̄_K)`;
* `x i`, for `i` simple, is a root homomorphism of the simple coroot `α_i^∨`, a root of `𝒯`;
* each `w ∈ W` has a lift `(g, w) ∈ grp` whose conjugation action preserves the splitting
  `(𝒯, {x_i})` and acts on `𝒯` as the image `σ ∈ Γ` of `w` acts on `T̂`,
  `(σ t)(y) = t(σ⁻¹ y)`.

The last condition says that the action of `W` on the dual group through `grp` is the L-action
`μ_G` attached to the based root datum of `G`, which the Galois action preserves since `d` is an
`F`-splitting. -/
structure IsDualGroupData (j : PinnedDualTorus d →* ComplexGL n)
    (x : d.rootIndex → Multiplicative ℂ →* ComplexGL n) : Prop where
  rational : IsRationalSplitting d
  torus_mem : ∀ t, (j t, (1 : W)) ∈ grp
  injective : Function.Injective j
  centralizer_le : ∀ g : ComplexGL n, (g, (1 : W)) ∈ grp → (∀ t, g * j t = j t * g) →
    g ∈ j.range
  roots_eq : ∀ y : cocharacterLattice d.toSplitPinning.torus, y ≠ 0 →
    ((∃ u, u ≠ 1 ∧ IsDualRootHom grp j y u) ↔ y ∈ Set.range d.toSplitPinning.rootDatum.coroot)
  root_hom : ∀ i ∈ d.toSplitPinning.base.support,
    IsDualRootHom grp j (d.toSplitPinning.rootDatum.coroot i) (x i)
  root_injective : ∀ i ∈ d.toSplitPinning.base.support, Function.Injective (x i)
  galois : ∀ w : W, ∃ g : ComplexGL n, (g, w) ∈ grp ∧
    (∀ t, g * j t * g⁻¹ = j (dualAct q (cocharacterLattice.galoisRepresentation F K d.torus) w t)) ∧
    ∀ i ∈ d.toSplitPinning.base.support, ∃ i' ∈ d.toSplitPinning.base.support, ∀ c,
      g * x i c * g⁻¹ = x i' c

/-- `grp` is the L-group of `G` with a homomorphic section `s₀ : w ↦ 1 × w` of `grp → W` fixing
the splitting: the data `(j, x)` are as in `IsDualGroupData`, `(j, x, s₀)` is a Γ-splitting in
the sense of `IsDualSplitting`, and `s₀(w)` acts on `𝒯` as `w` acts on `T̂`. -/
def IsLGroupSplitting (j : PinnedDualTorus d →* ComplexGL n)
    (x : d.rootIndex → Multiplicative ℂ →* ComplexGL n) (s₀ : W → ComplexGL n) : Prop :=
  IsDualGroupData grp d q j x ∧
    IsDualSplitting grp d.toSplitPinning.rootDatum d.toSplitPinning.base j x s₀ ∧
    ∀ w t, s₀ w * j t * (s₀ w)⁻¹ =
      j (dualAct q (cocharacterLattice.galoisRepresentation F K d.torus) w t)

end DualGroup

section Endoscopic

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  (dH : GaloisPinningData F K H) (q : W →* (K ≃ₐ[F] K))

/-- The quasi-split group `H` with the `F`-splitting `dH` is the endoscopic group of the
endoscopic datum `D` (LS §1.2): the dual group of `H` is `D.dual`, realized through the dual
torus `jH(T̂_H)` and simple root homomorphisms `xH`, and the action of `W` on it through
`𝓗 = D.group` is the L-action of `H`. -/
abbrev IsEndoscopicGroup (jH : PinnedDualTorus dH →* ComplexGL L.n)
    (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n) : Prop :=
  IsDualGroupData D.group dH q jH xH

/-- A root `y` of a torus `j(T̂)` of `Ĥ = D.dual` containing `s = j(s_T)` is killed by `s_T`:
`s_T(y) = 1`. This is one half of the description of the roots of `H` as the roots `α` of `G`
with `α^∨(s_T) = 1` (LS §1.3). -/
theorem apply_eq_one_of_isDualRootHom {Y : Type*} [AddCommGroup Y]
    (j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n) {sT : Multiplicative Y →* ℂˣ}
    (hs : j sT = D.s) {y : Y} {u : Multiplicative ℂ →* ComplexGL L.n}
    (hu : IsDualRootHom D.group j y u) (hu1 : u ≠ 1) : sT (ofAdd y) = 1 := by
  by_contra h
  apply hu1
  have key : ∀ c : ℂ, u (ofAdd ((sT (ofAdd y) : ℂ) * c)) = u (ofAdd c) := by
    intro c
    have h1 := hu.2 sT (ofAdd c)
    have hc : D.s * u (ofAdd c) = u (ofAdd c) * D.s :=
      D.commute_s_of_mem_dual (hu.1 (ofAdd c))
    rw [hs, hc, mul_inv_cancel_right, toAdd_ofAdd] at h1
    exact h1.symm
  have ha : (sT (ofAdd y) : ℂ) - 1 ≠ 0 := by
    intro h0
    apply h
    ext
    simpa [sub_eq_zero] using h0
  refine MonoidHom.ext fun d => ?_
  have hc : (sT (ofAdd y) : ℂ) * (toAdd d / ((sT (ofAdd y) : ℂ) - 1)) =
      toAdd d / ((sT (ofAdd y) : ℂ) - 1) + toAdd d := by
    field_simp
    ring
  have h2 := key (toAdd d / ((sT (ofAdd y) : ℂ) - 1))
  rw [hc, ofAdd_add, map_mul, ofAdd_toAdd] at h2
  rw [MonoidHom.one_apply]
  exact mul_eq_left.mp h2

end Endoscopic

section Admissible

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)

/-- The dual tori and Borel subgroups of the splittings of `Ĥ` and `Ĝ` match under `ξ`
(LS §1.3: `ξ(T̂_H) = T̂`, `ξ(B̂_H) ⊆ B̂`). With `ξ` the inclusion of matrix models, this says
that `jH ∘ ℓ^∨ = jG` for the map `ℓ : X_*(T̄_{H,K}) → X_*(T̄_K)` of character lattices of the dual
tori, and that `ℓ` maps the positive coroots of `H` (the positive roots of `T̂_H` in `B̂_H`) to
positive coroots of `G`. -/
structure IsCompatibleDualTori {n : ℕ} (jG : PinnedDualTorus dG →* ComplexGL n)
    (jH : PinnedDualTorus dH →* ComplexGL n)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus) :
    Prop where
  torus : ∀ t, jH (t.comp ℓ.toMultiplicative) = jG t
  positive : ∀ i, dH.toSplitPinning.base.IsPos i → ∃ i', dG.toSplitPinning.base.IsPos i' ∧
    ℓ (dH.toSplitPinning.rootDatum.coroot i) = dG.toSplitPinning.rootDatum.coroot i'

variable (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  {T TH : CommGroupScheme (Spec (CommRingCat.of F))}

/-- An admissible embedding `f : T_H → T` of maximal `F`-tori of `H` and of the quasi-split
group `G` (LS §1.3). Choosing Borel subgroups `B_H ⊇ T_H` and `B ⊇ T` over `K` amounts to
choosing `h_H ∈ H(K)`, `h ∈ G(K)` conjugating the tori `T̄_H`, `T̄` of the splittings onto
`T_H`, `T` (`IsConjugatingIso`, with `B_H = h_H B̄_H h_H⁻¹`, `B = h B̄ h⁻¹`). The resulting
isomorphism `T_H → T` is `e ∘ ℓ ∘ e_H⁻¹` on cocharacters, where `ℓ` matches the dual tori; the
embedding `f`, a homomorphism over `F`, is admissible when it is of this form for some choices. -/
def IsAdmissibleEmbedding (i : T.toGrp ⟶ G) (iH : TH.toGrp ⟶ H) (f : TH ⟶ T) : Prop :=
  ∃ (h : affinePoints G (CommAlgCat.of F K))
    (e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (hH : affinePoints H (CommAlgCat.of F K))
    (eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH),
    IsConjugatingIso dG i h e ∧ IsConjugatingIso dH iH hH eH ∧
    ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f = ℓ y ≫ e.hom

variable {G' : GroupScheme (Spec (CommRingCat.of F))}

/-- An admissible embedding `f : T_H → T` into a maximal `F`-torus `i : T → G'` of an inner form
`G'` of the quasi-split group `G`, where `ψ : G'(K) ≃ G(K)` is the map on `K`-points of an inner
twist `ψ : G' → G` (LS §1.2 (i), §1.3): there are an admissible embedding `f₀ : T_H → T₀` into a
maximal `F`-torus `i₀ : T₀ → G`, an isomorphism `g : T → T₀` over `F` and `x ∈ G(K)` with
`f ≫ g = f₀` and `i₀ ∘ g = Int(x) ∘ ψ ∘ i` on `K`-points. Thus `Int(x) ∘ ψ` maps `T` to `T₀`, and
its restriction to `T` is defined over `F`. -/
def IsAdmissibleEmbeddingTwist
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (i : T.toGrp ⟶ G') (iH : TH.toGrp ⟶ H) (f : TH ⟶ T) : Prop :=
  ∃ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (i₀ : T₀.toGrp ⟶ G) (f₀ : TH ⟶ T₀)
    (g : T ⟶ T₀) (x : affinePoints G (CommAlgCat.of F K)),
    IsAdmissibleEmbedding dG dH ℓ i₀ iH f₀ ∧ IsIso g ∧ f ≫ g = f₀ ∧
    ∀ t : affinePoints T.toGrp (CommAlgCat.of F K),
      affinePointsTarget T₀.toGrp i₀ (CommAlgCat.of F K)
          (affinePointsTarget T.toGrp (CommGroupScheme.groupHom g) (CommAlgCat.of F K) t) =
        x * ψ (affinePointsTarget T.toGrp i (CommAlgCat.of F K) t) * x⁻¹

/-- `γ_H ∈ H(F)` is an image of `γ_G ∈ G'(F)` (LS §1.3), for the map `ψ : G'(K) ≃ G(K)` of an
inner twist: there are a maximal `F`-torus `T_H` of `H` containing `γ_H = i_H(δ_H)`, an
admissible embedding `f₀ : T_H → T₀` into a maximal `F`-torus of `G`, and `x ∈ G(K)` with
`Int(x)(ψ(γ_G)) = f₀(δ_H)`. For `G`-regular `γ_H` and regular `γ_G` the torus `T_H` is
`Cent(γ_H, H)⁰`, and `Int(x) ∘ ψ` then maps `Cent(γ_G, G')⁰` onto `T₀ = Cent(f₀(δ_H), G)⁰`, so
this is LS's definition. -/
def IsImage (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G' (CommAlgCat.of F F)) : Prop :=
  ∃ (T₀ TH : CommGroupScheme (Spec (CommRingCat.of F))) (i₀ : T₀.toGrp ⟶ G)
    (iH : TH.toGrp ⟶ H) (f₀ : TH ⟶ T₀) (δH : affinePoints TH.toGrp (CommAlgCat.of F F))
    (x : affinePoints G (CommAlgCat.of F K)),
    IsAdmissibleEmbedding dG dH ℓ i₀ iH f₀ ∧
    affinePointsTarget TH.toGrp iH (CommAlgCat.of F F) δH = γH ∧
    x * ψ (GaloisPoint.extend F K G' γG) * x⁻¹ =
      affinePointsTarget T₀.toGrp i₀ (CommAlgCat.of F K) (GaloisPoint.extend F K T₀.toGrp
        (affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f₀) (CommAlgCat.of F F) δH))

end Admissible

section DualEmbedding

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  (dH : GaloisPinningData F K H) {T TH : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The map `X_*(T̄_{H,K}) → X_*(T_K)`, `y ↦ f ∘ e_H ∘ y`, induced by `e_H : T̄_{H,K} ≅ T_{H,K}`
and `f : T_H → T`. -/
def cocharacterTransport
    (eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH)
    (f : TH ⟶ T) :
    cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) :=
  Preadditive.rightComp _ (eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f)

/-- The embedding `e` of `T̂` into `D.dual` is the one attached to the admissible embedding
`f : T_H → T` and the choice `e_H` of a Borel subgroup `B_H ⊇ T_H` (LS §1.3): it is the
composite `T̂ ≅ T̂_H → Ĥ`, where `T̂ ≅ T̂_H` is dual to `f ∘ e_H` on cocharacters and
`jH : T̂_H → Ĥ = D.dual` is the dual torus of the splitting. Then `e.sT ∈ T̂` is the image
`s_T` of `s` (LS §1.3, §3.2). -/
def IsAdmissibleDualEmbedding (jH : PinnedDualTorus dH →* ComplexGL L.n)
    (eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH)
    (f : TH ⟶ T)
    (e : DualTorusEmbedding D (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))) :
    Prop :=
  ∀ t, e.hom t = jH (t.comp (cocharacterTransport dH eH f).toMultiplicative)

end DualEmbedding

end Langlands.Endoscopy.TransferFactor

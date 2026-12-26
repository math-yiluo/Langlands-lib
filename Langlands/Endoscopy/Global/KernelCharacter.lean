import Langlands.Endoscopy.Global.Auxiliary
import Langlands.Endoscopy.TransferFactor.RelativeStatements

/-! # The canonical character on the kernel of the auxiliary extension and its extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor (dualAct cocharacterMap)
open Multiplicative

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]

section Dual

variable (F)

/-- The cocharacter lattice `X_*(T)` over `F̄` of a commutative group scheme `T` over `F`. -/
abbrev DualLattice (T : CommGroupScheme (Spec (CommRingCat.of F))) : Type :=
  cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj T)

/-- The Galois action on `X_*(T)`. -/
abbrev dualGalois (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    Representation ℤ (Field.absoluteGaloisGroup F) (DualLattice F T) :=
  cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) T

/-- The complex dual torus `T̂ = Hom(X_*(T), ℂ^×)`. -/
abbrev DualTorus (T : CommGroupScheme (Spec (CommRingCat.of F))) : Type :=
  Multiplicative (DualLattice F T) →* ℂˣ

/-- A continuous 1-cocycle of `W` in `T̂`, for the action through `q : W → Γ`. -/
def IsContinuousDualCocycle {W : Type} [Group W] [TopologicalSpace W]
    (q : W →* Field.absoluteGaloisGroup F) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (c : W → DualTorus F T) : Prop :=
  TransferFactor.IsDualCocycle q (dualGalois F T) c ∧
    ∀ y, Continuous fun w => (c w (ofAdd y) : ℂ)

/-- A family attaching to every torus `T` over `F` and every map `c : W → T̂` a continuous
character of `T(𝔸)`: the shape of the Langlands correspondence
`H¹(W_F, T̂) → Hom(T(𝔸)/T(F), ℂ^×)` for tori. -/
abbrev GlobalTorusPairingFamily (W : Type) : Type 1 :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))),
    (W → DualTorus F T) → (AdelicGroupPoints F T.toGrp →ₜ* ℂˣ)

end Dual

/-- The properties of the global Langlands correspondence for tori `pair` used here
(Langlands, *Representations of abelian algebraic groups*; Borel, *Automorphic L-functions*,
§9; Labesse, *Cohomologie, L-groupes et fonctorialité*):
* `automorphic`: a continuous cocycle gives a character trivial on `T(F)`;
* `cohomologous`: the character depends only on the cohomology class of the cocycle;
* `natural`: functoriality for homomorphisms `f : T → T'` of tori over `F`. -/
structure IsGlobalTorusCorrespondence {W : Type} [Group W] [TopologicalSpace W]
    (q : W →* Field.absoluteGaloisGroup F) (pair : GlobalTorusPairingFamily F W) : Prop where
  automorphic : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    ∀ (c : W → DualTorus F T),
    IsContinuousDualCocycle F q T c →
      ∀ x, pair T c (AdelicGroupPoints.rational F T.toGrp x) = 1
  cohomologous : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    ∀ (c : W → DualTorus F T),
    IsContinuousDualCocycle F q T c → ∀ (t : DualTorus F T) (x : AdelicGroupPoints F T.toGrp),
    pair T (fun w => c w * (dualAct q (dualGalois F T) w t * t⁻¹)) x = pair T c x
  natural : ∀ (T T' : CommGroupScheme (Spec (CommRingCat.of F))),
    IsTorus T.toGrp → IsTorus T'.toGrp → ∀ (f : T ⟶ T')
    (c : W → DualTorus F T'), IsContinuousDualCocycle F q T' c →
    ∀ x, pair T (fun w => (c w).comp (cocharacterMap F (AlgebraicClosure F) f).toMultiplicative) x =
      pair T' c (affinePointsTarget T.toGrp (CommGroupScheme.groupHom f)
        (CommAlgCat.of F (Adeles F)) x)

section Splitting

variable {G : GroupScheme (Spec (CommRingCat.of F))}

/-- `u` is a root homomorphism of weight `x` for the dual torus `j` in `L.dual`: the
conditions of `IsDualRoot` for the given `u`. -/
def IsDualRootHom (L : MatrixLGroup (Field.absoluteGaloisGroup F)) (a : Choice F G)
    (j : TorusDualPoints a →* ComplexGL L.n) (x : a.lattice (AlgebraicClosure F))
    (u : ℂ → ComplexGL L.n) : Prop :=
  Function.Injective u ∧ (∀ r s, u (r + s) = u r * u s) ∧ (∀ r, u r ∈ L.dual) ∧
    (∀ i k, ∃ p : Polynomial ℂ, ∀ r, (u r).val i k = p.eval r) ∧
    ∀ z r, j z * u r * (j z)⁻¹ = u ((z (ofAdd x) : ℂ) * r)

variable {L : MatrixLGroup (Field.absoluteGaloisGroup F)}

/-- `s` is a continuous section of `L` over `Γ` preserving a `Γ`-splitting of `Ĝ`, for `G`
quasi-split: for a maximal torus `a` of `G` over `F` (in an `F`-Borel pair), a base `Δ` of the
roots of the dual torus `dm.embed a` (coroots of `a`) and root homomorphisms `u x` for `x ∈ Δ`,
conjugation by `s σ` acts on the dual torus by the Galois action of `a.torus`, `σ` permutes
`Δ`, and conjugation by `s σ` sends `u x` to `u (σ x)`. -/
def IsSplittingSection (dm : DualModel F G L) (s : Field.absoluteGaloisGroup F →* ComplexGL L.n) :
    Prop :=
  Continuous s ∧ (∀ σ, (s σ, σ) ∈ L.group) ∧
  ∃ (a : Choice F G) (Δ : Set (a.lattice (AlgebraicClosure F)))
      (u : a.lattice (AlgebraicClosure F) → ℂ → ComplexGL L.n),
    LinearIndependent ℤ (fun x : Δ => (x : a.lattice (AlgebraicClosure F))) ∧
    (∀ x, IsDualRoot a L (dm.embed a) x →
      ∃ c : a.lattice (AlgebraicClosure F) →₀ ℕ, (c.support : Set _) ⊆ Δ ∧
        (x = c.sum (fun y k => k • y) ∨ -x = c.sum (fun y k => k • y))) ∧
    (∀ x ∈ Δ, IsDualRoot a L (dm.embed a) x ∧ IsDualRootHom L a (dm.embed a) x (u x)) ∧
    ∀ σ, (∀ z, s σ * dm.embed a z * (s σ)⁻¹ =
        dm.embed a (z.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative)) ∧
      ∀ x ∈ Δ, torusAction a σ x ∈ Δ ∧
        ∀ r, s σ * u x r * (s σ)⁻¹ = u (torusAction a σ x) r

/-- The natural extension `ᴸG → ᴸT = T̂ ⋊ W` of the homomorphism `Ĝ → T̂` dual to a central
torus `e : T → G`, on the Weil form `L.weilPullback q` of the L-group `L` of `G` with dual
model `dm`. It is written as the 1-cocycle `map` with values in `T̂`, so that
`x ↦ (map x, w)` is a homomorphism to `T̂ ⋊ W`.
* `torus`: on the dual torus of a maximal torus `a` of `G`, `map` is dual to the inclusion
  `k : T → a.torus`;
* `natural`: `map` is trivial on the Weil form `w ↦ (s (q w), w)` of a Galois section `s`
  preserving a Γ-splitting of `Ĝ`. -/
structure CentralDualProjection {W : Type} [Group W] [TopologicalSpace W]
    (q : W →* Field.absoluteGaloisGroup F) (dm : DualModel F G L)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (e : T.toGrp ⟶ G) where
  map : (L.weilPullback q).group → DualTorus F T
  cocycle : ∀ x y, map (x * y) = map x * dualAct q (dualGalois F T) x.1.2 (map y)
  continuous : ∀ y, Continuous fun x => (map x (ofAdd y) : ℂ)
  torus : ∀ (a : Choice F G) (k : T ⟶ a.torus), CommGroupScheme.groupHom k ≫ a.inclusion = e →
    ∀ (z : TorusDualPoints a) (hz : (dm.embed a z, (1 : W)) ∈ (L.weilPullback q).group),
      map ⟨_, hz⟩ = z.comp (cocharacterMap F (AlgebraicClosure F) k).toMultiplicative
  natural : ∃ s : Field.absoluteGaloisGroup F →* ComplexGL L.n, IsSplittingSection dm s ∧
    ∀ w (h : (s (q w), w) ∈ (L.weilPullback q).group), map ⟨_, h⟩ = 1

end Splitting

/-- A map `f` on `𝒢'` with values in `T̂` that is a cocycle for the action through `𝒢' → W`,
continuous, and factors through `𝒢' → W` as `c`, gives a continuous cocycle `c` of `W`. -/
theorem Setting.Datum.isContinuousDualCocycle_of_factors {S : Setting F} (D : S.Datum)
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : D.datum.group → DualTorus F T) (c : S.W → DualTorus F T)
    (hf : ∀ x y, f (x * y) = f x * dualAct S.projection.toMonoidHom (dualGalois F T)
      (x : ComplexGL S.L.untwisted.n × S.W).2 (f y))
    (hcont : ∀ y, Continuous fun x => (f x (ofAdd y) : ℂ))
    (hc : ∀ x, f x = c (x : ComplexGL S.L.untwisted.n × S.W).2) :
    IsContinuousDualCocycle F S.projection.toMonoidHom T c := by
  obtain ⟨s, hsc, hs⟩ := D.datum.split
  let t : S.W → D.datum.group := fun w => ⟨s w, (hs w).1⟩
  have ht : ∀ w, c w = f (t w) := fun w => by
    rw [hc]
    exact congrArg c (hs w).2.symm
  refine ⟨fun w w' => ?_, fun y => ?_⟩
  · have hm : t (w * w') = t w * t w' := Subtype.ext (map_mul s w w')
    rw [ht (w * w'), ht w, ht w', hm, hf]
    exact congrArg (fun u => f (t w) * dualAct S.projection.toMonoidHom (dualGalois F T) u
      (f (t w'))) (hs w).2
  · have hcont' : Continuous t := hsc.subtype_mk _
    have : (fun w => (c w (ofAdd y) : ℂ)) = (fun x => (f x (ofAdd y) : ℂ)) ∘ t :=
      funext fun w => by simp only [Function.comp, ht w]
    rw [this]
    exact (hcont y).comp hcont'

namespace Realization.Auxiliary

variable {S : Setting F} {D : S.Datum} {R : Realization D} (A : R.Auxiliary)

/-- The kernel `C̃'` of `G̃' → G'`. -/
abbrev Kernel : CommGroupScheme (Spec (CommRingCat.of F)) := A.extension.globalKernel.Z

/-- `ξ̃'(x)` as a point of the Weil form of `ᴸG̃'`. -/
def embeddingPoint (x : D.datum.group) :
    (A.galoisL.weilPullback S.projection.toMonoidHom).group :=
  ⟨A.embedding x, A.mem x⟩

theorem embeddingPoint_mul (x y : D.datum.group) :
    A.embeddingPoint (x * y) = A.embeddingPoint x * A.embeddingPoint y :=
  Subtype.ext (map_mul A.embedding x y)

theorem embeddingPoint_snd (x : D.datum.group) :
    ((A.embeddingPoint x : ComplexGL A.galoisL.n × S.W)).2 = (x : ComplexGL S.L.untwisted.n × S.W).2 :=
  A.lies_over x

/-- A natural extension `ᴸG̃' → ᴸC̃'` of the map `Ĝ̃' → Ĉ'` dual to the inclusion of the
kernel `C̃'` in `G̃'`. -/
abbrev KernelProjection : Type :=
  CentralDualProjection S.projection.toMonoidHom (A.dualModel A.index)
    (A.extension.globalKernel.embed A.index)

/-- `c : W → Ĉ'` is the parameter of `λ̃'` for `P`: `P ∘ ξ̃'` factors through `𝒢' → W` as `c`;
that is, `c` is the composite `W → 𝒢' → ᴸG̃' → ᴸC̃'` for any section of `𝒢' → W`. -/
def IsKernelParameter (P : A.KernelProjection) (c : S.W → DualTorus F A.Kernel) : Prop :=
  ∀ x : D.datum.group, P.map (A.embeddingPoint x) = c (x : ComplexGL S.L.untwisted.n × S.W).2

variable {A}

/-- The parameter is unique. -/
theorem IsKernelParameter.unique {P : A.KernelProjection} {c₁ c₂ : S.W → DualTorus F A.Kernel}
    (h₁ : A.IsKernelParameter P c₁) (h₂ : A.IsKernelParameter P c₂) : c₁ = c₂ := by
  obtain ⟨s, -, hs⟩ := D.datum.split
  funext w
  have h := (h₁ ⟨s w, (hs w).1⟩).symm.trans (h₂ ⟨s w, (hs w).1⟩)
  change c₁ (s w).2 = c₂ (s w).2 at h
  rwa [(hs w).2] at h

/-- The parameter is a continuous 1-cocycle of `W` in `Ĉ'`. -/
theorem IsKernelParameter.isContinuousDualCocycle {P : A.KernelProjection}
    {c : S.W → DualTorus F A.Kernel} (h : A.IsKernelParameter P c) :
    IsContinuousDualCocycle F S.projection.toMonoidHom A.Kernel c := by
  refine D.isContinuousDualCocycle_of_factors (fun x => P.map (A.embeddingPoint x)) c
    (fun x y => ?_) (fun y => ?_) h
  · rw [A.embeddingPoint_mul, P.cocycle, A.embeddingPoint_snd]
  · exact (P.continuous y).comp ((A.continuous.subtype_mk _ : Continuous A.embeddingPoint))

variable (A)

/-- `χ` is the canonical character `λ̃'` of `C̃'(𝔸)/C̃'(F)` attached to `ξ̃'` and `P`: the
character given by the torus correspondence `pair` on the parameter of `P ∘ ξ̃'`
(Arthur, *A stable trace formula I*, p. 58; Langlands–Shelstad, *On the definition of transfer
factors*, (4.4)). -/
def IsCanonicalCharacter (pair : GlobalTorusPairingFamily F S.W) (P : A.KernelProjection)
    (χ : A.extension.globalKernel.Character) : Prop :=
  ∃ c, A.IsKernelParameter P c ∧ ∀ z, χ.character z = pair A.Kernel c z

variable {A}

/-- The canonical character is unique. -/
theorem IsCanonicalCharacter.unique {pair : GlobalTorusPairingFamily F S.W}
    {P : A.KernelProjection} {χ₁ χ₂ : A.extension.globalKernel.Character}
    (h₁ : A.IsCanonicalCharacter pair P χ₁) (h₂ : A.IsCanonicalCharacter pair P χ₂) :
    χ₁ = χ₂ := by
  obtain ⟨c₁, hc₁, e₁⟩ := h₁
  obtain ⟨c₂, hc₂, e₂⟩ := h₂
  obtain rfl := hc₁.unique hc₂
  obtain ⟨χ₁, p₁⟩ := χ₁
  obtain ⟨χ₂, p₂⟩ := χ₂
  have : χ₁ = χ₂ := ContinuousMonoidHom.ext fun z => (e₁ z).trans (e₂ z).symm
  subst this
  rfl

/-- Natural maps differing by the coboundary of `t ∈ Ĉ'` give the same canonical character. -/
theorem IsCanonicalCharacter.of_coboundary {pair : GlobalTorusPairingFamily F S.W}
    (hpair : IsGlobalTorusCorrespondence S.projection.toMonoidHom pair)
    {P P' : A.KernelProjection} (t : DualTorus F A.Kernel)
    (hP : ∀ x, P'.map x = P.map x * (dualAct S.projection.toMonoidHom (dualGalois F A.Kernel)
      (x : ComplexGL A.galoisL.n × S.W).2 t * t⁻¹))
    {χ : A.extension.globalKernel.Character} (h : A.IsCanonicalCharacter pair P χ) :
    A.IsCanonicalCharacter pair P' χ := by
  obtain ⟨c, hc, e⟩ := h
  refine ⟨fun w => c w * (dualAct S.projection.toMonoidHom (dualGalois F A.Kernel) w t * t⁻¹),
    fun x => ?_, fun z => ?_⟩
  · rw [hP, hc, A.embeddingPoint_snd]
  · rw [e, hpair.cohomologous A.Kernel A.extension.globalKernel.induced.isTorus c
      hc.isContinuousDualCocycle]

end Realization.Auxiliary

/-- The map `Ĝ' → Ĝ̃' → Ĉ'` is trivial: on the elements of `𝒢'` over `1 ∈ W` (the group
`Ĝ'`), `P ∘ ξ̃'` is trivial. It is dual to the trivial composite `C̃' → G̃' → G'`. -/
def Realization.Auxiliary.KernelTrivialStatement : Prop :=
  ∀ (S : Setting F) (D : S.Datum) (R : Realization D) (A : R.Auxiliary) (P : A.KernelProjection)
    (x : D.datum.group), (x : ComplexGL S.L.untwisted.n × S.W).2 = 1 →
      P.map (A.embeddingPoint x) = 1

namespace Realization.Auxiliary

variable {S : Setting F} {D : S.Datum} {R : Realization D} (A : R.Auxiliary)

theorem dualAct_one {T : CommGroupScheme (Spec (CommRingCat.of F))} (w : S.W) :
    dualAct S.projection.toMonoidHom (dualGalois F T) w 1 = 1 :=
  MonoidHom.one_comp _

/-- Under `KernelTrivialStatement`, the parameter exists: `w ↦ P(ξ̃'(s w))` for a section `s`. -/
theorem exists_kernelParameter (h : KernelTrivialStatement (F := F)) (P : A.KernelProjection) :
    ∃ c, A.IsKernelParameter P c := by
  obtain ⟨s, -, hs⟩ := D.datum.split
  refine ⟨fun w => P.map (A.embeddingPoint ⟨s w, (hs w).1⟩), fun x => ?_⟩
  let u : D.datum.group := ⟨s (x : ComplexGL S.L.untwisted.n × S.W).2, (hs _).1⟩
  have hy : ((u⁻¹ * x : D.datum.group) : ComplexGL S.L.untwisted.n × S.W).2 = 1 := by
    change ((u : ComplexGL S.L.untwisted.n × S.W).2)⁻¹ * (x : ComplexGL S.L.untwisted.n × S.W).2 = 1
    rw [show (u : ComplexGL S.L.untwisted.n × S.W).2 = (x : ComplexGL S.L.untwisted.n × S.W).2
      from (hs _).2]
    exact inv_mul_cancel _
  have hx : x = u * (u⁻¹ * x) := (mul_inv_cancel_left u x).symm
  conv_lhs => rw [hx]
  rw [A.embeddingPoint_mul, P.cocycle, h S D R A P _ hy, dualAct_one]
  exact mul_one (P.map (A.embeddingPoint u))

/-- Under `KernelTrivialStatement` and the torus correspondence, the canonical character
exists. -/
theorem exists_canonicalCharacter (h : KernelTrivialStatement (F := F))
    {pair : GlobalTorusPairingFamily F S.W}
    (hpair : IsGlobalTorusCorrespondence S.projection.toMonoidHom pair)
    (P : A.KernelProjection) : ∃ χ, A.IsCanonicalCharacter pair P χ := by
  obtain ⟨c, hc⟩ := A.exists_kernelParameter h P
  exact ⟨⟨pair A.Kernel c, hpair.automorphic A.Kernel A.extension.globalKernel.induced.isTorus
    c hc.isContinuousDualCocycle⟩,
    c, hc, fun _ => rfl⟩

end Realization.Auxiliary

/-- `e : Z → G*` is the embedding of the central induced torus `Z` of the K-group `G` in the
quasi-split inner form `G*`: it is central, and every frame of the twist carries the
embedding `Z → G_i` of each component to `e`. -/
def Setting.IsStarEmbedding (S : Setting F) (Z : GlobalCentralTorus S.G)
    (e : Z.Z.toGrp ⟶ S.twist.star.G) : Prop :=
  IsCentral e ∧ ∀ h ∈ S.twist.frames, ∀ (i : S.G.Index) {T : Over (Spec (CommRingCat.of F))}
    (a : T ⟶ barSpec F) (z : T ⟶ Z.Z.toGrp.X),
    (h.ψ none (some i)).toFun a (z ≫ (Z.embed i).hom.hom) = z ≫ e.hom.hom

namespace Realization.Auxiliary.Central

variable {S : Setting F} {D : S.Datum} {R : Realization D} {A : R.Auxiliary}
  {Z : GlobalCentralTorus S.G} (C : A.Central Z)

/-- A natural extension `ᴸG̃' → ᴸZ̃'` of the map `Ĝ̃' → Ẑ̃'` dual to the inclusion of `Z̃'` in
`G̃'`. -/
abbrev TorusProjection : Type :=
  CentralDualProjection S.projection.toMonoidHom (A.dualModel A.index) (C.torus.embed A.index)

/-- `PZt` restricts to `P` along `C̃' → Z̃'`. -/
def IsKernelCompatible (PZt : C.TorusProjection) (P : A.KernelProjection) : Prop :=
  ∀ x, (PZt.map x).comp (cocharacterMap F (AlgebraicClosure F) C.inject).toMultiplicative =
    P.map x

/-- On `Ĝ'`, the map `PZ : ᴸG → ᴸZ` is dual to the embedding `Z → G'`: on the dual torus of
a maximal torus `b` of `G'` and for `k : Z → b` with `k ≫ b.inclusion = C.embed`, it is dual
to `k`. -/
def IsDualCompatible {e : Z.Z.toGrp ⟶ S.twist.star.G}
    (PZ : CentralDualProjection S.projection.toMonoidHom S.dualModel e) : Prop :=
  ∀ (b : Choice F R.group.G) (k : Z.Z ⟶ b.torus),
    CommGroupScheme.groupHom k ≫ b.inclusion = C.embed →
    ∀ (z : TorusDualPoints b) (hz : (R.dualModel.embed b z, (1 : S.W)) ∈ D.datum.group),
      PZ.map ⟨_, D.datum.le hz⟩ =
        z.comp (cocharacterMap F (AlgebraicClosure F) k).toMultiplicative

/-- `c : W → Ẑ̃'` is the parameter of the canonical extension: `PZt ∘ ξ̃'` is the product of
`c` (through `𝒢' → W`) and the pullback along `Z̃' → Z` of `PZ` on `𝒢' ⊂ ᴸG`. -/
def IsExtensionParameter {e : Z.Z.toGrp ⟶ S.twist.star.G} (PZt : C.TorusProjection)
    (PZ : CentralDualProjection S.projection.toMonoidHom S.dualModel e)
    (c : S.W → DualTorus F C.torus.Z) : Prop :=
  ∀ x : D.datum.group, PZt.map (A.embeddingPoint x) =
    c (x : ComplexGL S.L.untwisted.n × S.W).2 *
      (PZ.map ⟨x.1, D.datum.le x.2⟩).comp
        (cocharacterMap F (AlgebraicClosure F) C.project).toMultiplicative

variable {C}

/-- The parameter of the extension is unique. -/
theorem IsExtensionParameter.unique {e : Z.Z.toGrp ⟶ S.twist.star.G} {PZt : C.TorusProjection}
    {PZ : CentralDualProjection S.projection.toMonoidHom S.dualModel e}
    {c₁ c₂ : S.W → DualTorus F C.torus.Z}
    (h₁ : C.IsExtensionParameter PZt PZ c₁) (h₂ : C.IsExtensionParameter PZt PZ c₂) :
    c₁ = c₂ := by
  obtain ⟨s, -, hs⟩ := D.datum.split
  funext w
  have h := mul_right_cancel ((h₁ ⟨s w, (hs w).1⟩).symm.trans (h₂ ⟨s w, (hs w).1⟩))
  change c₁ (s w).2 = c₂ (s w).2 at h
  rwa [(hs w).2] at h

variable (C)

/-- `χ` is the canonical extension of `λ̃'` to `Z̃'(𝔸)/Z̃'(F)` attached to `PZt` and `PZ`
(Arthur, *A stable trace formula I*, p. 58; the global analogue of Langlands–Shelstad, *On the
definition of transfer factors*, (4.4)). -/
def IsCanonicalExtension (pair : GlobalTorusPairingFamily F S.W)
    {e : Z.Z.toGrp ⟶ S.twist.star.G} (PZt : C.TorusProjection)
    (PZ : CentralDualProjection S.projection.toMonoidHom S.dualModel e)
    (χ : C.torus.Character) : Prop :=
  ∃ c, C.IsExtensionParameter PZt PZ c ∧ ∀ z, χ.character z = pair C.torus.Z c z

variable {C}

/-- The canonical extension is unique. -/
theorem IsCanonicalExtension.unique {pair : GlobalTorusPairingFamily F S.W}
    {e : Z.Z.toGrp ⟶ S.twist.star.G} {PZt : C.TorusProjection}
    {PZ : CentralDualProjection S.projection.toMonoidHom S.dualModel e}
    {χ₁ χ₂ : C.torus.Character}
    (h₁ : C.IsCanonicalExtension pair PZt PZ χ₁) (h₂ : C.IsCanonicalExtension pair PZt PZ χ₂) :
    χ₁ = χ₂ := by
  obtain ⟨c₁, hc₁, e₁⟩ := h₁
  obtain ⟨c₂, hc₂, e₂⟩ := h₂
  obtain rfl := hc₁.unique hc₂
  obtain ⟨χ₁, p₁⟩ := χ₁
  obtain ⟨χ₂, p₂⟩ := χ₂
  have : χ₁ = χ₂ := ContinuousMonoidHom.ext fun z => (e₁ z).trans (e₂ z).symm
  subst this
  rfl

end Realization.Auxiliary.Central

/-- The canonical extension of `λ̃'` exists and restricts to `λ̃'` on `C̃'(𝔸)` (Arthur, *A
stable trace formula I*, p. 58). The hypotheses: `e` embeds `Z` in `G*`, `pair` is a torus
correspondence, `PZt` restricts to `P` along `C̃' → Z̃'`, and `PZ` is dual on `Ĝ'` to the
embedding `Z → G'`. -/
def Realization.Auxiliary.Central.CanonicalExtensionStatement : Prop :=
  ∀ (S : Setting F) (D : S.Datum) (R : Realization D) (A : R.Auxiliary)
    (Z : GlobalCentralTorus S.G) (C : A.Central Z) (e : Z.Z.toGrp ⟶ S.twist.star.G),
    S.IsStarEmbedding Z e →
    ∀ (pair : GlobalTorusPairingFamily F S.W),
    IsGlobalTorusCorrespondence S.projection.toMonoidHom pair →
    ∀ (P : A.KernelProjection) (PZt : C.TorusProjection)
      (PZ : CentralDualProjection S.projection.toMonoidHom S.dualModel e),
    C.IsKernelCompatible PZt P → C.IsDualCompatible PZ →
    ∃ χ, C.IsCanonicalExtension pair PZt PZ χ ∧
      ∀ χ₀ : A.extension.globalKernel.Character, A.IsCanonicalCharacter pair P χ₀ →
        ∀ y : A.KernelPoints,
          χ.character (affinePointsTarget A.extension.globalKernel.Z.toGrp
            (CommGroupScheme.groupHom C.inject) (CommAlgCat.of F (Adeles F)) y) =
            χ₀.character y

end Langlands.Endoscopy.Global

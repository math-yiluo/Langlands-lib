# Cocharacters of the split centre of a Levi subgroup lying in the derived group

Module `Langlands.Endoscopy.Weighted.CoverDerivedCocharacter`. It imports
`Langlands.Endoscopy.Weighted.SimplyConnectedLevi` and states one proposition,
`Langlands.Endoscopy.Weighted.CoverDerivedCocharacterStatement`. The module does not prove it.

## Setting

The data are those of `SimplyConnectedLevi`: a centralizer point `P` with its connected
reductive group `D = P.D`, a Levi subgroup `R` of `D` (`L.l ≫ L.p : L.R ⟶ D`), a split torus
`A₀` of `D` (`i₀ : A₀ ⟶ D`) with a Euclidean realization `Rr` of its relative roots, the split
central torus `A_R` of `R` (`V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)`, with
`V.f : A_R ⟶ A₀`), the Levi subgroup `L_Q` of a face (`FLv : FaceLevi Rr V Q`), and:

- `CL : CoverLevi FLv`: the derived group `CL.d : D_der ⟶ D`, the simply connected cover
  `CL.π : D_sc ⟶ D_der` (`CL.isCover : IsSimplyConnectedDerivedCover CL.d CL.π`), and the
  preimages `L_sc ⊇ R_sc` of `L_Q ⊇ R` in `D_sc` (`CL.levi`, `CL.small`) with the induced map
  `CL.πR : R_sc ⟶ R`;
- `CA : CoverArrangement CL`: a Euclidean realization for `L_sc`, the split central torus
  `A_{R_sc} = CA.Vs.torus` of `R_sc`, and `CA.τ : A_{R_sc} ⟶ A_R` compatible with `CL.πR`
  (`CA.compat`).

## The statement

```lean
def CoverDerivedCocharacterStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C)
    {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
    (Rr : RootRealization i₀ R) (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _))
    {Q : Finset E} (FLv : FaceLevi Rr V Q) (CL : CoverLevi FLv)
    (CA : CoverArrangement.{u, v, w, w'} CL) (ν : cocharacterLattice V.torus)
    (κ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ CL.derived),
    κ ≫ CL.d = CommGroupScheme.groupHom (ν ≫ V.f) ≫ i₀ →
      ∃ n : ℕ, 0 < n ∧ ∃ νs : cocharacterLattice CA.Vs.torus, νs ≫ CA.τ = n • ν
```

In words: let `ν` be a cocharacter of `A_R` such that the cocharacter `ν ≫ V.f ≫ i₀` of `D`
factors through the derived group, `κ ≫ CL.d = ν ≫ V.f ≫ i₀` for a homomorphism
`κ : 𝔾ₘ ⟶ D_der`. Then there are a positive integer `n` and a cocharacter `νs` of the split
central torus `A_{R_sc}` of the cover with `νs ≫ τ = n • ν` in the cocharacter lattice of
`A_R` (written additively, so `n • ν` is the `n`-th power of `ν`).

Equivalently, `τ(A_{R_sc})` contains the identity component of `A_R ∩ D_der` up to isogeny:
`τ` maps the rational cocharacter space of `A_{R_sc}` onto the cocharacters of `A_R` that lie
in the derived group. The statement asks only for this inclusion.

## Mathematical origin

The statement is derived from Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4, pp. 144–147. There `𝔞_{R_sc}` is identified with the part of
`𝔞_R` orthogonal to `𝔞_D`, a step used without comment when the weight `v^L_R` is compared with
`v^{L_sc}_{R_sc}` (p. 147). This statement is the group-theoretic half of that identification:
the cocharacters of `A_R` in the derived group come from `A_{R_sc}`. The other half is that
these cocharacters span the part of `𝔞_R` orthogonal to `𝔞_D`.

The expected argument:

1. A positive multiple of `κ` lifts through the central isogeny `D_sc → D_der` to a
   cocharacter `ψ` of `D_sc`.
2. `ψ ≫ D_sc → D` is a multiple of `ν ≫ V.f ≫ i₀`, which lies in `R`
   (`V.inLevi`). So `ψ` factors through the preimage `R_sc` (`CL.preimageR`), and its
   image under `CL.πR` is a multiple of `ν ≫ V.fM`.
3. `A_R` is central in `R` (`V.centralizer`). The commutators of `ψ` with `R_sc` therefore lie
   in the finite kernel of `D_sc → D`. Since `R_sc` is connected, `ψ` is central in `R_sc`.
4. A split central cocharacter of the connected reductive group `R_sc` has a positive multiple
   in the split central torus `A_{R_sc}`. The rational characters of `R_sc` restrict
   injectively, with finite cokernel, to the characters of `CA.Vs.torus` (`CA.Vs.injective`,
   `CA.Vs.finiteIndex`).
5. By `CA.compat`, `νs ≫ τ` and a multiple of `ν` have the same image in `R`. The map
   `V.fM : A_R → R` is injective on cocharacters, because every character of `A_R` has a
   positive multiple restricted from `R` (`V.finiteIndex`).

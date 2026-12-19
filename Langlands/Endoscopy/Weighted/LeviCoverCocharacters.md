# Cocharacters of `R_sc` adapted to a chamber of a face Levi subgroup

Source: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4, pp. 144–147. There \(L_{sc}\) is the preimage of
a Levi subgroup \(L\) of the connected centralizer \(D\) in the simply
connected cover \(D_{SC}\) of its derived group, and the Iwasawa
decomposition \(L_{sc}(F)=U_{Q_L}(F)\,R_{sc}(F)\,K_{L_{sc}}\) is used on
p. 146. This module supplies the cocharacter of \(R_{sc}\) along which that
decomposition is taken: its centralizer in \(L_{sc}\) is \(R_{sc}\), and its
dynamic unipotent subgroup maps into \(U_{Q_L}\). The construction is not in
the source, which takes the decomposition as known.

## Setting

As in `Langlands.Endoscopy.Weighted.CentralizerCover`: `C : CentralizerModel P`
with connected centralizer \(D\) = `P.D`, `L : CentralizerLevi C` with Levi
subgroup \(R\) = `L.R` of \(D\), a root realization `Rr : RootRealization i₀ R`
of a split torus `A₀` of \(D\) with roots `R` in a Euclidean space `E`, a Levi
torus `V` (the split component \(A_R\) = `V.torus` of \(R\), with
`V.f : A_R ⟶ A₀`), a face `Q` with face Levi subgroup
`FLv : FaceLevi Rr V Q` (the centralizer \(L_Q\) of the cocharacter
`FLv.ν` of \(A_R\)), `Cv : CentralizerCover L` (the simply connected cover
\(D_{SC}\) of the derived group of \(D\) and the preimage \(R_{sc}\) =
`Cv.leviSc` of \(R\)), and `FC : FaceCover Cv FLv` (the preimage \(L_{sc}\) =
`FC.group` of \(L_Q\), with `FC.π : L_sc ⟶ L_Q` and `FC.rS : R_sc ⟶ L_sc`).

## Results

In namespace `Langlands.Endoscopy.Weighted.RootRealization`:

- `characterForm α`: the pairing with a character `α` of `A₀`, extended to a
  real linear form on \(\mathbb R\otimes X_*(A_0)\); `characterForm_tmul`
  evaluates it on `1 ⊗ ν`.
- `exists_mem_of_mem_relativeRoots`: every relative root `α` of `A₀` in `G`
  is realized by a vector `a ∈ R` of the realized subspace `Rr.space`, with
  `⟪a, Rr.vector ν⟫ = ⟨α, ν⟩` for every cocharacter `ν` of `A₀`.
- `exists_isGenericCocharacter_combination`: let `f : A ⟶ A₀` with `A` a
  split torus, `ν`, `ν'` cocharacters of `A`, and suppose the vector of
  `ν' ≫ f` is regular, in the subspace `Rr.subtorusSpace f`, for the roots
  `leviRoots R (posSet R (Rr.vector (ν ≫ f)))` of the Levi subgroup of the
  face of `ν`. Then for some `n > 0` the cocharacter `n • ν + ν'` of `A` is
  generic for `CommGroupScheme.groupHom f ≫ i` (`IsGenericCocharacter`): it
  pairs nontrivially with every relative root of `A` in `G`.

In namespace `Langlands.Endoscopy.Weighted`:

- `FaceCover.exists_cocharacter FC ν' hν'`: for a cocharacter `ν'` of \(A_R\)
  whose vector is regular, in \(\mathfrak a_R\) = `Rr.subtorusSpace V.f`, for
  the roots `leviRoots R Q` of \(L_Q\), there is a cocharacter `νs` of
  \(R_{sc}\) such that the centralizer of `νs ≫ FC.rS` in \(L_{sc}\) is
  represented by `FC.rS`, and
  `Dynamic.unipotent (νs ≫ FC.rS) ≤ (Dynamic.unipotent (groupHom ν' ≫ V.fM ≫ FLv.rL)).comap FC.π`:
  `FC.π` maps the dynamic unipotent subgroup of `νs` in \(L_{sc}\) into the
  dynamic unipotent subgroup \(U_{L_Q}(\nu')\) of \(\nu'\) in \(L_Q\).

## Proofs

- `exists_mem_of_mem_relativeRoots`: the linear form `characterForm α`,
  transported to `Rr.space` through `Rr.equiv`, is represented by a vector
  `a` of `Rr.space` by the Riesz representation (`InnerProductSpace.toDual`).
  The root realization's characterization of `R` (`Rr.roots`) puts `a` in
  `R`.
- `exists_isGenericCocharacter_combination`: choose `N` larger than
  \(\sum_{a\in R}|\langle a, v(\nu'f)\rangle|\). A relative root of `A` is the
  restriction `f ≫ α` of a relative root `α` of `A₀` that is nonzero on `A`
  (`mem_roots_comp_iff`); realize `α` by `a ∈ R`. If \(\langle\alpha,\nu
  f\rangle\ne0\), then \(|N\langle\alpha,\nu f\rangle|\ge N >
  |\langle\alpha,\nu' f\rangle|\), so the pairing with `N • ν + ν'` is
  nonzero. If \(\langle\alpha,\nu f\rangle=0\), then `a` is orthogonal to the
  vector of `ν`, so `a` lies in `leviRoots` of the face of `ν`; its
  restriction to the subspace of `A` is nonzero because `f ≫ α ≠ 0` and the
  lattice pairing of the split torus `A` is perfect; regularity of `ν'` then
  makes \(\langle\alpha,\nu' f\rangle\ne0\).
- `FaceCover.exists_cocharacter`: with `ν` = `FLv.ν` and the face `Q` written
  as the face of `ν`, the previous result gives `n > 0` with `n • ν + ν'`
  generic for \(A_R\) in \(D\). For a split torus,
  `IsSplitTorus.dynamicCentralizer_eq_torusCentralizer` identifies the
  centralizer of the generic cocharacter with the centralizer of \(A_R\),
  which is \(R\) (`V.centralizer`). `CoverPreimage.exists_preimage_cocharacter`
  (module `Langlands.GroupScheme.SimplyConnected.CoverDynamicLift`) gives a
  cocharacter `νs` of \(R_{sc}\) with centralizer \(R_{sc}\) in \(D_{SC}\)
  and with `Dynamic.unipotent (νs ≫ Cv.iR ≫ Cv.πD ≫ Cv.d)` equal to the
  dynamic unipotent subgroup of `n • ν + ν'` in \(D\).
  - Centralizer: since `FC.incl` is a monomorphism,
    `Dynamic.centralizer_eq_comap_of_mono` computes the centralizer of
    `νs ≫ FC.rS` in \(L_{sc}\) as the preimage of its centralizer in
    \(D_{SC}\), and `IsRepresentedBy.comap_of_comp` with `FC.inLevi`
    identifies it with `FC.rS`.
  - Unipotent subgroup: `Dynamic.unipotent_le_comap` maps it into the
    preimage under `FC.π` of the dynamic unipotent subgroup of
    `νs ≫ FC.rS ≫ FC.π` in \(L_Q\). Because \(L_Q\) is a closed subgroup of
    \(D\) (the centralizer `FLv.represents`), both dynamic unipotent subgroups
    in \(L_Q\) are preimages of those in \(D\)
    (`Dynamic.unipotent_eq_comap_of_isClosedSubgroup`). In \(D\) the
    cocharacter `n • ν + ν'` is the combination of the commuting
    cocharacters `ν` and `ν'` (`groupHom_zsmul_add_comp`), and on the
    centralizer of `ν`, which contains \(L_Q\), its dynamic unipotent
    subgroup agrees with that of `ν'`
    (`Dynamic.centralizer_inf_unipotent_combination`).
